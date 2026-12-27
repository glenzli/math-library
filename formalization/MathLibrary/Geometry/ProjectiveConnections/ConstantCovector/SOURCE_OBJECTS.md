# #h-3cf848758b00e883 常一形式联络的曲率

习题 #h-b4c7414d76d18f57（常一形式联络的曲率）：**2.2　直线轨迹与非零曲率。** 对常一形式 $\alpha$ 所给的 $\widehat D$，采用 $R(X,Y)Z=\widehat D_X\widehat D_Y Z-\widehat D_Y\widehat D_X Z-\widehat D_{[X,Y]}Z$。用常向量场计算 $R(X,Y)Z$。当 $n\ge2$ 且 $\alpha\ne0$ 时，取一组三个向量使结果非零。

解答 #h-075d020c18ce9edf（对应 @h-b4c7414d76d18f57）：**2.2　直线轨迹与非零曲率。** 令 $A_X Z=\alpha(X)Z+\alpha(Z)X$。当 $X,Y,Z$ 都是常向量场时，$[X,Y]=0$，且 $\widehat D_Y Z=A_Y Z$ 仍是常向量场，因此 $R(X,Y)Z=(A_XA_Y-A_YA_X)Z$。写 $A_X=\alpha(X)I+X\otimes\alpha$，标量部分在交换子中相消，而
$$
(X\otimes\alpha)(Y\otimes\alpha)(Z)
=\alpha(Y)\alpha(Z)X.
$$
所以 $R(X,Y)Z=\alpha(Z)\bigl(\alpha(Y)X-\alpha(X)Y\bigr)$。既然 $n\ge2$ 且 $\alpha\ne0$，可以取 $\alpha(X)=1$、$Y\in\ker\alpha$ 非零，并令 $Z=X$。此时 $R(X,Y)X=-Y\ne0$。
