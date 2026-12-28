# #h-117312d1654cc461 非对角矩阵的平方根 Newton 首步

习题 #h-16ea20e14185ed92：设 $A=\begin{pmatrix}4&1\\0&4\end{pmatrix}$，主平方根为 $S=\begin{pmatrix}2&1/4\\0&2\end{pmatrix}$。从 $X_0=I$ 进行一步平方根 Newton 迭代，核对误差恒等式 $X_1-S=\tfrac12X_0^{-1}(X_0-S)^2$。

解答 #h-29eae4614f7d9ad3（对应 @h-16ea20e14185ed92）：首步 $X_1=\tfrac12(I+A)=\begin{pmatrix}5/2&1/2\\0&5/2\end{pmatrix}$，故 $X_1-S=\begin{pmatrix}1/2&1/4\\0&1/2\end{pmatrix}$。用矩阵乘法计算 $\tfrac12 X_0^{-1}(X_0-S)^2$ 得到同一矩阵。
