module {
  func.func @triton_loop_tiled_add_after(%arg0: memref<?xi8>, %arg1: memref<?xi8>, %arg2: memref<?xf32> {tt.divisibility = 16 : i32, tt.tensor_kind = 0 : i32}, %arg3: memref<?xf32> {tt.divisibility = 16 : i32, tt.tensor_kind = 0 : i32}, %arg4: i32, %arg5: memref<?xf32> {tt.divisibility = 16 : i32, tt.tensor_kind = 1 : i32}, %arg6: i32, %arg7: i32, %arg8: i32, %arg9: i32, %arg10: i32, %arg11: i32, %arg12: i32, %arg13: i32) attributes {SyncBlockLockArgIdx = 0 : i64, WorkspaceArgIdx = 1 : i64, global_kernel = "local", mix_mode = "aiv", parallel_mode = "simd"} {
    %c0 = arith.constant 0 : index
    %c4 = arith.constant 4 : index
    %c4_i32 = arith.constant 4 : i32
    %0 = arith.muli %arg11, %c4_i32 : i32
    %1 = arith.index_cast %0 : i32 to index
    %2 = arith.index_cast %arg6 : i32 to index
    %3 = arith.muli %arg8, %c4_i32 : i32
    %4 = arith.index_cast %3 : i32 to index
    scf.for %iv = %1 to %2 step %4 {
      %reinterpret_cast = memref.reinterpret_cast %arg2 to offset: [%iv], sizes: [4], strides: [1] : memref<?xf32> to memref<4xf32, strided<[1], offset: ?>>
      %alloc = memref.alloc() : memref<4xf32>
      %5 = arith.addi %iv, %c4 : index
      %6 = arith.maxsi %iv, %c0 : index
      %7 = arith.minsi %5, %6 : index
      %8 = arith.subi %7, %iv : index
      %9 = arith.subi %5, %7 : index
      %10 = arith.maxsi %iv, %2 : index
      %11 = arith.minsi %5, %10 : index
      %12 = arith.subi %11, %iv : index
      %13 = arith.maxsi %8, %c0 : index
      %14 = arith.addi %8, %9 : index
      %15 = arith.minsi %14, %12 : index
      %16 = arith.subi %15, %13 : index
      %subview = memref.subview %reinterpret_cast[%13] [%16] [1] : memref<4xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1], offset: ?>>
      %subview_0 = memref.subview %alloc[%13] [%16] [1] : memref<4xf32> to memref<?xf32, strided<[1], offset: ?>>
      memref.copy %subview, %subview_0 : memref<?xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1], offset: ?>>
      %17 = bufferization.to_tensor %alloc restrict writable : memref<4xf32> to tensor<4xf32>
      %reinterpret_cast_1 = memref.reinterpret_cast %arg3 to offset: [%iv], sizes: [4], strides: [1] : memref<?xf32> to memref<4xf32, strided<[1], offset: ?>>
      %alloc_2 = memref.alloc() : memref<4xf32>
      %subview_3 = memref.subview %reinterpret_cast_1[%13] [%16] [1] : memref<4xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1], offset: ?>>
      %subview_4 = memref.subview %alloc_2[%13] [%16] [1] : memref<4xf32> to memref<?xf32, strided<[1], offset: ?>>
      memref.copy %subview_3, %subview_4 : memref<?xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1], offset: ?>>
      %18 = bufferization.to_tensor %alloc_2 restrict writable : memref<4xf32> to tensor<4xf32>
      %19 = arith.sitofp %arg4 : i32 to f32
      %20 = tensor.empty() : tensor<4xf32>
      %21 = linalg.fill ins(%19 : f32) outs(%20 : tensor<4xf32>) -> tensor<4xf32>
      %22 = arith.mulf %18, %21 : tensor<4xf32>
      %23 = arith.addf %17, %22 : tensor<4xf32>
      %reinterpret_cast_5 = memref.reinterpret_cast %arg5 to offset: [%iv], sizes: [4], strides: [1] : memref<?xf32> to memref<4xf32, strided<[1], offset: ?>>
      %extracted_slice = tensor.extract_slice %23[%13] [%16] [1] : tensor<4xf32> to tensor<?xf32>
      %subview_6 = memref.subview %reinterpret_cast_5[%13] [%16] [1] : memref<4xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1], offset: ?>>
      bufferization.materialize_in_destination %extracted_slice in writable %subview_6 : (tensor<?xf32>, memref<?xf32, strided<[1], offset: ?>>) -> ()
    }
    return
  }
}
