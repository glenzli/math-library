# #h-104d13c48449ccd0 对角矩阵的 Denman–Beavers 首步与极限

习题 #h-2f32d3ea89ec81a7：对 $A=\operatorname{diag}(4,9)$，计算 Denman–Beavers 迭代的第一步和 $Y_\infty,Z_\infty$，并说明两个极限为何互逆。

解答 #h-02a4151d75bc2c1e（对应 @h-2f32d3ea89ec81a7）：取 $Y_0=A$、$Z_0=I$，每一步保留对角形式。第一步为 $Y_1=\operatorname{diag}(5/2,5)$ 与 $Z_1=\operatorname{diag}(5/8,5/9)$。$S=\operatorname{diag}(2,3)$ 的平方为 $A$，谱在开右半平面，故两个极限是 $S$ 与 $S^{-1}=\operatorname{diag}(1/2,1/3)$。关系 $Y_j=AZ_j$ 在每一步成立，极限满足 $S=AS^{-1}$。
