# #h-f7cdd7f01b23f4e8 相反对角元的 Newton 符号迭代


习题 #h-9541bd4e2054dc59：从 $A=\operatorname{diag}(2,-2)$ 出发，计算矩阵符号 Newton 迭代 $X_{j+1}=(X_j+X_j^{-1})/2$ 的前两步，并说明为什么趋于 $\operatorname{diag}(1,-1)$。

解答 #h-1cfc7b8133c971c8（对应 @h-9541bd4e2054dc59）：初始化 $X_0=A$。两个对角逆分别为 $X_0^{-1}=\operatorname{diag}(1/2,-1/2)$、$X_1^{-1}=\operatorname{diag}(4/5,-4/5)$，给出 $X_1=\operatorname{diag}(5/4,-5/4)$、$X_2=\operatorname{diag}(41/40,-41/40)$。一般地，$X_j=\operatorname{diag}(u_j,-u_j)$，其中 $u_0=2$，$u_{j+1}=(u_j+u_j^{-1})/2$。因为两个特征值分别位于开右、左半平面，实际矩阵符号迭代各步可逆并趋于谱符号。该符号分别在值为 $2$ 和 $-2$ 的坐标特征向量上乘以 $1$ 和 $-1$，所以极限是 $\operatorname{diag}(1,-1)$，且 $u_j\to1$。

原题 `ch194-ex02` 与同册解答 `ch194-ex02-answer` 配对。
