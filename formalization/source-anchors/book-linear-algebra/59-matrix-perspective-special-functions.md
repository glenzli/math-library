# #h-7fb6794f300e7f52 平方与逆的矩阵透视

推论 #h-b91b0b2172bcc2a5（平方与逆透视的联合凸性）。若 $A$ 为复 Hermitian 矩阵且 $B$ 正定，则平方的矩阵透视为 $\mathcal P_{x\mapsto x^2}(A,B)=AB^{-1}A$。若 $A,B$ 都正定，则逆函数的矩阵透视为 $\mathcal P_{x\mapsto x^{-1}}(A,B)=BA^{-1}B$。

二者在各自的定义域上关于 $A,B$ 联合凸于 Löwner 序。对两组合法输入及 $t\in[0,1]$，设 $A_t=tA_1+(1-t)A_2$、$B_t=tB_1+(1-t)B_2$，则

$$
A_t B_t^{-1} A_t \preceq t A_1 B_1^{-1} A_1+(1-t) A_2 B_2^{-1} A_2,
$$

而在两个分子也都正定时，

$$
B_t A_t^{-1} B_t \preceq t B_1 A_1^{-1} B_1+(1-t) B_2 A_2^{-1} B_2.
$$

原对象见 `books/linear-algebra/177_matrix_perspectives_and_joint_convexity.md` 推论177.2及其所用的识别式。
