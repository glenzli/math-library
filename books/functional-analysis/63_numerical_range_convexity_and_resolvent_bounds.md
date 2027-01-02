# 第六十三章　数值域：不用寻找特征向量，也能看见算子作用的复平面范围

数值域由有界算子在单位向量上的二次型 $\langle Ax,x\rangle$ 的取值构成，是一种不同于谱的算子几何量。它即使在算子非正规时也具有凸性，并包含足以估计谱位置及数值域外预解范数的信息。本章通过二维压缩证明 Toeplitz–Hausdorff 凸性定理，进一步刻画正规算子的闭数值域与谱的凸包之间的关系。

## 63.1 定义与二维压缩

令 $H$ 为非零复 Hilbert 空间，内积对第一个变量线性。对 $A\in\mathcal B(H)$ 定义数值域
$$
 W(A)=\{\langle Ax,x\rangle:\|x\|=1\}\subset\mathbb C,
$$
数值半径为 $w(A)=\sup_{\|x\|=1}|\langle Ax,x\rangle|$。由 Cauchy–Schwarz，$w(A)\le\|A\|$。

若 $M\subset H$ 是有限维非零子空间、$P_M$ 为正交投影，则压缩算子为 $A_M=P_MA|_M$，对 $x\in M$ 且 $\|x\|=1$，
$$
 \langle A_Mx,x\rangle=\langle Ax,x\rangle.
$$
因此 $W(A_M)\subset W(A)$。由此可借助有限维压缩研究原算子的数值域。注意 $A_M$ 的定义不要求 $M$ 为 $A$ 的不变子空间；压缩算子的谱一般也不包含于 $A$ 的谱。

## 63.2 二阶矩阵的数值域是一张填充椭圆

**引理 63.1（二维球面参数化）。** 对单位向量 $x=(x_1,x_2)\in\mathbb C^2$，令
$$
 u=(2\operatorname{Re}(\overline{x_1}x_2),
 2\operatorname{Im}(\overline{x_1}x_2),|x_1|^2-|x_2|^2).
$$
则 $|u|=1$，并且每个实三维单位向量均可这样表示。

**证明。** 前两分量平方和为 $4|x_1|^2|x_2|^2$，加第三分量平方恰等于 $(|x_1|^2+|x_2|^2)^2=1$。反之，给定 $u$，若 $u_3\ne-1$，选 $x_1=\sqrt{(1+u_3)/2}$ 为正实数，$x_2=(u_1+i u_2)/(2x_1)$。由于 $u_1^2+u_2^2=1-u_3^2$，有 $|x_2|^2=(1-u_3)/2$，故所得单位向量对应给定球面参数。若 $u_3=-1$，直接取 $x=(0,1)$。证毕。

**定理 63.2（二阶数值域的椭圆性）。** 任意 $2\times2$ 复矩阵 $B$ 的数值域是一个（允许退化为线段或单点的）填充椭圆，并且凸。

**证明。** 三个自伴矩阵
$$
 X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad
 Y=\begin{pmatrix}0&-i\\i&0\end{pmatrix},\quad
 Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}
$$
与单位阵在复矩阵空间中组成一组复线性基（可由矩阵元素直接验证）。写 $B=b_0 I+b_1 X+b_2Y+b_3Z$，则单位向量的二次型为
$$
 \langle Bx,x\rangle=b_0+b_1u_1+b_2u_2+b_3u_3
$$
其中 $u$ 正是引理 63.1 的球面参数。令 $T:\mathbb R^3\to\mathbb R^2\simeq\mathbb C$ 为由右端线性部分确定的实线性映射，因定义域维数更大，$\ker T$ 含非零向量。故 $T(S^2)=T(\overline B_3)$：一个闭球内点 $v$ 沿 $\ker T$ 中非零向量确定的直线移动，可与球面相交，且在该直线上像保持不变。反向包含显然。因此 $W(B)$ 是 $b_0+T(\overline B_3)$，即闭球的仿射像。由线性映射的实奇异值分解，其像为填充椭圆，有奇异值为零时退化为线段或单点，特别地必为凸集。证毕。

由于实线性映射具有非平凡核，单位球面的像与闭单位球的像相同，因此所得二维椭圆包含内部而不只包含边界。

## 63.3 Toeplitz–Hausdorff 凸性与谱位置

**定理 63.3（数值域凸性）。** 任意有界复 Hilbert 空间算子 $A$ 的 $W(A)$ 为凸集。

**证明。** 取两个数值域中的点 $\langle Ax,x\rangle,\langle Ay,y\rangle$，其中 $x,y$ 是单位向量。令 $M=\operatorname{span}\{x,y\}$。若它维数为一，两个点相同；否则在任一正交归一基下 $A_M$ 是二阶矩阵。压缩的数值域含有两个给定点且由定理 63.2 为凸集，故包含连接两点的线段。又 $W(A_M)\subset W(A)$，所以该线段属于原数值域。证毕。

**定理 63.4（数值域外的谱排除与预解界）。** 设 $z\notin\overline{W(A)}$，记 $d_z=\operatorname{dist}(z,\overline{W(A)})>0$。则 $zI-A$ 有界可逆，且
$$
 \|(zI-A)^{-1}\|\le d_z^{-1}. \tag{63.1}
$$
特别地，$\sigma(A)\subset\overline{W(A)}$。

**证明。** 对单位向量 $x$，由 Cauchy–Schwarz，
$$
 \|(zI-A)x\|\ge|\langle (zI-A)x,x\rangle|
 =|z-\langle Ax,x\rangle|\ge d_z .
$$
由齐次性知对所有 $x\in H$ 有 $\|(zI-A)x\|\ge d_z\|x\|$，故 $zI-A$ 单射且值域闭。又 $W(A^*)=\{\overline w:w\in W(A)\}$，故 $\overline z I-A^*=(zI-A)^*$ 具有相同的范数下界，其核为零。由 Hilbert 空间伴随关系 $(\operatorname{ran}(zI-A))^\perp=\ker((zI-A)^*)=\{0\}$，原值域稠密；结合其闭性，原值域等于全空间，故 $zI-A$ 有界可逆，且逆范数不超过 $d_z^{-1}$。证毕。

特别地，在无限维空间有范数下界仅保证单射及闭值域，未必推出可逆性；对伴随算子的范数下界则保证原值域的稠密性。

## 63.4 正规算子的数值域与凸谱包络

**推论 63.5（正规情形的闭凸谱包络）。** 若 $N$ 正规，则
$$
 \overline{W(N)}=\operatorname{conv}(\sigma(N)),
$$
其中右边是紧谱集在复平面中的凸包。

**证明。** 第六十二章的谱测度给出单位向量 $v$ 对应的概率测度 $\mu_v$，且
$$
 \langle Nv,v\rangle=\int_{\sigma(N)}z\,d\mu_v(z).
$$
由概率测度下的积分属于谱集的闭凸包，知 $W(N)\subset\overline{\operatorname{conv}(\sigma(N))}$。根据 Carathéodory 定理在实二维的情形，每个凸包元素为至多三个谱点的凸组合。因此紧谱集的凸包为紧集（由三个谱点及三项权重组成的闭单纯形参数的紧积作连续映射得到），故 $W(N)\subset\operatorname{conv}(\sigma(N))$。另一方面，定理 63.4 给 $\sigma(N)\subset\overline{W(N)}$，后者闭且凸，故包含整个凸包。合并两个包含即得结论。证毕。

该等式并不保证数值域自身闭合：例如在无原子的乘法模型中，某些凸包边界极值不能由任何单位向量的概率测度精确达到，但可通过单位向量列逼近这些极值。上述等式一般不适用于非正规算子。取
$$
 A=\begin{pmatrix}0&M\\0&0\end{pmatrix},\qquad M>0.
$$
其谱只有零，但 $W(A)$ 是半径 $M/2$ 的闭圆盘：二次型为 $Mx_2\overline{x_1}$，模至多 $M/2$，通过改变两坐标的模与相对相位可得到该闭圆盘内任意点。因此相同的谱并不能确定一般算子的数值域。下一章将进一步量化谱之外的预解范数如何反映这种差别。

## 习题

<div data-mb-exercise="ch63-ex01">

**63.1** 对 $A=\operatorname{diag}(1+i,3-i)$，求 $W(A)$、谱与数值半径，并判断数值域与谱是否相同。

</div>

<div data-mb-exercise="ch63-ex02">

**63.2** 对 $A=\begin{pmatrix}0&4\\0&0\end{pmatrix}$，求数值域及数值半径，比较 $\sigma(A)$ 的凸包。

</div>

<div data-mb-exercise="ch63-ex03">

**63.3** 若 $W(A)\subset\{z:\operatorname{Re}z\ge2\}$，证明对 $\operatorname{Re}z<2$，$zI-A$ 可逆且 $\|(zI-A)^{-1}\|\le(2-\operatorname{Re}z)^{-1}$。

</div>

<div data-mb-exercise="ch63-ex04">

**63.4** 对有界自伴算子 $A$，证明数值域属于实轴且闭包等于谱的最小值到最大值的闭区间。说明区间端点是否必由某个单位向量达到。

</div>

<div data-mb-exercise="ch63-ex05">

**63.5** 在 $L^2([0,1])$ 上取乘法算子 $(Af)(t)=tf(t)$（Lebesgue 测度）。证明其数值域恰为开区间 $(0,1)$，而谱是闭区间 $[0,1]$。

</div>

[本章习题解答](SOLUTIONS.md#第六十三章)
