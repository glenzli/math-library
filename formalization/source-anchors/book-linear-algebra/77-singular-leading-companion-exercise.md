# #h-e6488e7668f0f8b8 奇异最高次系数的块伴随束

习题 #h-21720702e53bf91d（练习179.2）。以指定阶数二构造 $P(z)=\operatorname{diag}(z^2-1,z+2)$ 的块伴随束，求全部有限特征值及代数重数，并说明普通伴随矩阵公式的适用条件。

解答 #h-b809f6c07c585157（对应 @h-21720702e53bf91d）。三个系数矩阵依次为 $\operatorname{diag}(-1,2)$、$\operatorname{diag}(0,1)$ 和 $\operatorname{diag}(1,0)$。在块坐标中，实际束为
$$
L(z)=\begin{pmatrix}zI_2&-I_2\\ \operatorname{diag}(-1,2)&\operatorname{diag}(z,1)\end{pmatrix}.
$$
它的行列式恰是 $(z^2-1)(z+2)$，有限根为 $1,-1,-2$，各有代数重数一。最高次系数的行列式为零，无法用需要其逆的普通伴随矩阵公式，四阶一次束的剩余代数重数一出现在无穷远。

原题 `ch179-ex02` 与同册解答 `ch179-ex02-answer` 配对。
