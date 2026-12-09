module {
  func.func @triton_loop_reduce_max_before(%arg0: memref<?xi8>, %arg1: memref<?xi8>, %arg2: memref<?xf32> {tt.divisibility = 16 : i32, tt.tensor_kind = 0 : i32}, %arg3: memref<?xf32> {tt.divisibility = 16 : i32, tt.tensor_kind = 1 : i32}, %arg4: i32, %arg5: i32, %arg6: i32, %arg7: i32, %arg8: i32, %arg9: i32, %arg10: i32) attributes {SyncBlockLockArgIdx = 0 : i64, WorkspaceArgIdx = 1 : i64, global_kernel = "local", mix_mode = "aiv", parallel_mode = "simd"} {
    %c0 = arith.constant 0 : index
    %c4 = arith.constant 4 : index
    %cst_init = arith.constant -1000.0 : f32
    %0 = tensor.empty() : tensor<4xf32>
    %1 = linalg.fill ins(%cst_init : f32) outs(%0 : tensor<4xf32>) -> tensor<4xf32>
    %n = arith.index_cast %arg4 : i32 to index
    %res = scf.for %iv = %c0 to %n step %c4 iter_args(%acc = %1) -> (tensor<4xf32>) {
      %reinterpret_cast = memref.reinterpret_cast %arg2 to offset: [%iv], sizes: [4], strides: [1] : memref<?xf32> to memref<4xf32, strided<[1], offset: ?>>
      %alloc = memref.alloc() : memref<4xf32>
      %subview = memref.subview %reinterpret_cast[0] [4] [1] : memref<4xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1], offset: ?>>
      %subview_0 = memref.subview %alloc[0] [4] [1] : memref<4xf32> to memref<?xf32, strided<[1]>>
      memref.copy %subview, %subview_0 : memref<?xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1]>>
      %tile = bufferization.to_tensor %alloc restrict writable : memref<4xf32> to tensor<4xf32>
      %cmp = arith.cmpf ogt, %tile, %acc : tensor<4xf32>
      %nan = arith.cmpf une, %tile, %tile : tensor<4xf32>
      %cond = arith.ori %cmp, %nan : tensor<4xi1>
      %next = arith.select %cond, %tile, %acc : tensor<4xi1>, tensor<4xf32>
      scf.yield %next : tensor<4xf32>
    }
    %reinterpret_cast_1 = memref.reinterpret_cast %arg3 to offset: [0], sizes: [4], strides: [1] : memref<?xf32> to memref<4xf32, strided<[1], offset: ?>>
    %subview_2 = memref.subview %reinterpret_cast_1[0] [4] [1] : memref<4xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1], offset: ?>>
    bufferization.materialize_in_destination %res in writable %subview_2 : (tensor<4xf32>, memref<?xf32, strided<[1], offset: ?>>) -> ()
    return
  }
}
