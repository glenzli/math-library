# 第三十六章　辛路径从恒等矩阵出发，为什么起点的穿越只能记一半

判断一条周期 Hamilton 轨道的线性扰动时，经常遇到从恒等矩阵出发的一条辛矩阵路径。每当矩阵出现特征值一，某些初始方向被送回自身，于是其图 Lagrange 平面与对角线相交。恒等矩阵必然就在这个交叠集上，因此前面只允许两端横截的相对 Maslov 指标还不够。本章把局部符号差的构造延至端点交叠的情形，再以此定义 Conley–Zehnder 指标并计算基本旋转块。

## 36.1 半符号差的端点约定

沿用[三元符号余循环一章](35_lagrangian_signature_cocycle_and_relative_maslov_index.md)。固定参考 Lagrange 平面 $L_*$，取任意连续路径 $L(t)$（即使端点不横截）。利用有限细分 $t_0<\cdots<t_m$ 和各段固定的共同横截补空间 $N_j$，仍定义

$$
\mu_*(L)=\frac12\sum_j
\big(\sigma_{N_j}(L(t_{j+1}))-\sigma_{N_j}(L(t_j))\big),
$$

局部读数 $\sigma_N(L)$ 在辛图坐标里就是对称图矩阵的符号差。上一章已证明换图只在连通的小邻域内添加常数，所以同样的共同细分论证证明该半符号差与细分及图的选择无关。矩形同伦拼接小格的消去论证也仍成立，因而固定端点同伦不改变指标。

若参考平面维数为 $m$，写 $d(t)=\dim(L(t)\cap L_*)$，则局部符号差的奇偶为 $m-d(t)\pmod2$。对细分求和时中间读数的奇偶相消，故

$$
2\mu_*(L)\equiv d(t_0)-d(t_m)\pmod2.
$$

因此一般路径的值为半整数；端点两边交维数同奇偶时为整数。若某端点沿同伦移动但交维数保持不变，那么其端点路径上所有局部图矩阵核维数不变，签名局部不变并给指标零，故这种同伦也不改指标。

## 36.2 正则穿越的内点和端点公式

设路径可微。取穿越时刻 $t_*$，令 $E=L(t_*)\cap L_*$。在共同横截图内可写 $L(t)=\{(q,S(t)q)\}$、$L_*=\{(q,0)\}$，$S(t)$ 实对称，$E$ 对应 $\ker S(t_*)$。定义穿越型为

$$
\Gamma_{t_*}(v,w)=\omega(v,\dot w(t_*)),\qquad v,w\in E,
$$

其中 $w(t)\in L(t)$ 是可微延拓。依[第二十章](20_lagrangian_grassmannian_and_maslov_crossing.md)的验证，其值不依赖延拓，且在图坐标里就是 $S'(t_*)$ 限制于核的双线性型。若它非退化，称穿越正则。

为准确确定端点权重，把图矩阵在 $E\oplus E^\perp$ 下写成

$$
S(t)=\begin{pmatrix}C(t)&D(t)\\D(t)^{\mathsf T}&F(t)\end{pmatrix},
\quad C(t_*)=D(t_*)=0,\quad F(t_*)\text{ 可逆}.
$$

由块合同消元，符号差等于 $\operatorname{sgn}F(t)+\operatorname{sgn}(C(t)-D(t)F(t)^{-1}D(t)^{\mathsf T})$。第二项内部矩阵在 $t_*$ 附近等于 $(t-t_*)\Gamma_{t_*}+o(|t-t_*|)$；第一项的惯性数恒定。正则性使穿越孤立，并使第二项的左、右符号差分别为 $-\operatorname{sgn}\Gamma_{t_*}$ 与 $+\operatorname{sgn}\Gamma_{t_*}$，而穿越点本身为零。因此内点贡献完整符号差；初始端点只看到右侧，终止端点只看到左侧，贡献各为一半。于是所有穿越正则时

$$
\boxed{
\mu_*(L)=\frac12\operatorname{sgn}\Gamma_{t_0}
+\sum_{t_0<t_*<t_m}\operatorname{sgn}\Gamma_{t_*}
+\frac12\operatorname{sgn}\Gamma_{t_m}.}
\tag{36.1}
$$

无交叠的端点项取零。由于交叠集闭且每个正则穿越孤立，紧区间内只有有限个这样的穿越。对非正则穿越，式 (36.1) 不可直接读出，但 36.1 节的图签名定义依然有效。

## 36.3 辛矩阵的图空间与 Conley–Zehnder 指标

令 $(V,\omega)$ 为 $2n$ 维标准实辛空间，在 $V\oplus V$ 上取

$$
\Omega((v_1,w_1),(v_2,w_2))
=-\omega(v_1,v_2)+\omega(w_1,w_2).
$$

对辛矩阵 $A$（即 $\omega(Av,Aw)=\omega(v,w)$），其图 $\Gamma_A=\{(v,Av):v\in V\}$ 是 $2n$ 维 Lagrange 平面；反过来，与 $0\oplus V$ 横截的 Lagrange 平面正是这种图。取对角 Lagrange 平面 $\Delta=\Gamma_I$ 为参考，则 $\Gamma_A\cap\Delta$ 对应 $\ker(A-I)$。

设连续辛路径 $A:[0,1]\to Sp(2n,\mathbb R)$ 满足 $A(0)=I$，且 $\det(A(1)-I)\ne0$。定义

$$
\mu_{\rm CZ}(A)=\mu_\Delta(\Gamma_{A(t)}).
$$

初端交维数为 $2n$，终端交维数为零，所以由半符号差的奇偶公式，它必为整数。这就是本章的 Conley–Zehnder 指标，约定逆时针的小正角旋转有指标一。若两条辛路径在始终满足这些端点条件下同伦，起点恒定、终点保持横截，指标不变。由于直和时可用两个路径各自的补空间组成直和补空间，局部签名相加，故 $\mu_{\rm CZ}$ 对辛直和也相加。

当 $A(t)$ 可微时，在特征值一的空间 $E=\ker(A(t_*)-I)$ 上，沿图延拓 $(w,A(t)w)$ 得穿越型

$$
\Gamma_{t_*}(v,w)=\omega(A(t_*)v,\dot A(t_*)w)
=\omega(v,\dot A(t_*)w),\qquad v,w\in E .
\tag{36.2}
$$

它为实对称型（由辛条件求导亦可验证）。若全部穿越正则，就用 (36.1) 求指标，其中终端项零。特别若只把恒等矩阵初端贡献算成完整符号差，即使最简单的正旋转也会多算一倍。

## 36.4 两类标准块的读数

在二维辛平面中，使用逆时针旋转矩阵

$$
R(\theta)=\begin{pmatrix}\cos\theta&-\sin\theta\\
\sin\theta&\cos\theta\end{pmatrix}.
$$

路径 $R(\phi t)$，其中 $\phi\notin2\pi\mathbb Z$。穿越发生在 $\phi t\in2\pi\mathbb Z$，式 (36.2) 给整个平面上的穿越型 $\phi\langle v,w\rangle$。若 $\phi>0$，初端贡献一，内部每次完整旋转贡献二。若 $\phi<0$，各符号反向，而负角度的取整应使用向下取整。因此统一得到

$$
\boxed{\mu_{\rm CZ}(R(\phi t))=2\left\lfloor\frac{\phi}{2\pi}\right\rfloor+1.}
\tag{36.3}
$$

另一类是正双曲块 $H(t)=\operatorname{diag}(e^{\lambda t},e^{-\lambda t})$，$\lambda\ne0$。唯一穿越在 $t=0$，穿越型矩阵为 $\begin{pmatrix}0&-\lambda\\-\lambda&0\end{pmatrix}$，有一正一负，故 $\mu_{\rm CZ}=0$。两类路径的末端都可能没有特征值一，但旋转数和伸缩性质给出了不同指标。对于由多个这种类型的二维块组成的路径，总指标由各块相加即可计算。

## 习题

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 在相对于水平平面的图坐标上取 $S(t)=\operatorname{diag}(t,-t,1)$，$0\le t\le1$。求初端穿越型和半符号差指标。再将第二对角项由 $-t$ 改为 $t$，比较结果。

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 对二维旋转路径分别取总角 $\pi/3,7\pi/2,-\pi/3,-5\pi$，列出内部穿越次数并算 Conley–Zehnder 指标。

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 取由 $R(5\pi t)$ 与 $\operatorname{diag}(e^{2t},e^{-2t})$ 组成的四维辛直和路径，求指标。检查最后时刻是否允许定义此指标。

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 对 $R(\phi t^3)$，$0<\phi<\pi$，初端穿越型是零。用半符号差定义的同伦不变性计算指标，并说明为什么不能直接代入正则穿越公式得到零。

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 证明若两个辛矩阵路径从 $I$ 出发，沿固定辛坐标的共轭互相对应，其 Conley–Zehnder 指标相同。解释为什么共轭不改变首端或末端交维数。

</div>

[查看本章题解](SOLUTIONS.md#第三十六章)
