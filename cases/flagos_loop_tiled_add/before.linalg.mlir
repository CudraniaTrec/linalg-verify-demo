module {
  func.func @triton_loop_tiled_add_before(%arg0: memref<?xi8>, %arg1: memref<?xi8>, %arg2: memref<?xf32> {tt.divisibility = 16 : i32, tt.tensor_kind = 0 : i32}, %arg3: memref<?xf32> {tt.divisibility = 16 : i32, tt.tensor_kind = 0 : i32}, %arg4: memref<?xf32> {tt.divisibility = 16 : i32, tt.tensor_kind = 1 : i32}, %arg5: i32, %arg6: i32, %arg7: i32, %arg8: i32, %arg9: i32, %arg10: i32, %arg11: i32) attributes {SyncBlockLockArgIdx = 0 : i64, WorkspaceArgIdx = 1 : i64, global_kernel = "local", mix_mode = "aiv", parallel_mode = "simd"} {
    %c4 = arith.constant 4 : index
    %c4_i32 = arith.constant 4 : i32
    %0 = arith.muli %arg9, %c4_i32 : i32
    %1 = arith.index_cast %0 : i32 to index
    %2 = arith.index_cast %arg5 : i32 to index
    %3 = arith.muli %arg6, %c4_i32 : i32
    %4 = arith.index_cast %3 : i32 to index
    scf.for %iv = %1 to %2 step %4 {
      %reinterpret_cast = memref.reinterpret_cast %arg2 to offset: [%iv], sizes: [4], strides: [1] : memref<?xf32> to memref<4xf32, strided<[1], offset: ?>>
      %alloc = memref.alloc() : memref<4xf32>
      %5 = arith.addi %iv, %c4 : index
      %6 = arith.maxsi %iv, %2 : index
      %7 = arith.minsi %5, %6 : index
      %8 = arith.subi %7, %iv : index
      %subview = memref.subview %reinterpret_cast[0] [%8] [1] : memref<4xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1], offset: ?>>
      %subview_0 = memref.subview %alloc[0] [%8] [1] : memref<4xf32> to memref<?xf32, strided<[1]>>
      memref.copy %subview, %subview_0 : memref<?xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1]>>
      %9 = bufferization.to_tensor %alloc restrict writable : memref<4xf32> to tensor<4xf32>
      %reinterpret_cast_1 = memref.reinterpret_cast %arg3 to offset: [%iv], sizes: [4], strides: [1] : memref<?xf32> to memref<4xf32, strided<[1], offset: ?>>
      %alloc_2 = memref.alloc() : memref<4xf32>
      %subview_3 = memref.subview %reinterpret_cast_1[0] [%8] [1] : memref<4xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1], offset: ?>>
      %subview_4 = memref.subview %alloc_2[0] [%8] [1] : memref<4xf32> to memref<?xf32, strided<[1]>>
      memref.copy %subview_3, %subview_4 : memref<?xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1]>>
      %10 = bufferization.to_tensor %alloc_2 restrict writable : memref<4xf32> to tensor<4xf32>
      %11 = arith.addf %9, %10 : tensor<4xf32>
      %reinterpret_cast_5 = memref.reinterpret_cast %arg4 to offset: [%iv], sizes: [4], strides: [1] : memref<?xf32> to memref<4xf32, strided<[1], offset: ?>>
      %extracted_slice = tensor.extract_slice %11[0] [%8] [1] : tensor<4xf32> to tensor<?xf32>
      %subview_6 = memref.subview %reinterpret_cast_5[0] [%8] [1] : memref<4xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1], offset: ?>>
      bufferization.materialize_in_destination %extracted_slice in writable %subview_6 : (tensor<?xf32>, memref<?xf32, strided<[1], offset: ?>>) -> ()
    }
    return
  }
}
