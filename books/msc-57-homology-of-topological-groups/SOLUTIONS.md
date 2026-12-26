# 习题解答

## 第一章

<div data-mb-solution="ch01-sol01" data-mb-for="ch01-ex01">

**解答 1.1。** 每个奇异单形的定义域连通，所以到离散空间的奇异单形必为常值。链复形因而是三个一点空间的链复形的直和。同调集中在零次，$H_0(G;k)=ke_0\oplus ke_1\oplus ke_2$。

对零单形，外积把两点类送到它们的点对类。因此

$$
e_i\star e_j=e_{i+j},\qquad
\Delta(e_j)=e_j\otimes e_j,\qquad
\varepsilon(e_j)=1_k,\qquad
S(e_j)=e_{-j},
$$

其中下标在模三意义下计算。左反极方程在 $e_j$ 上变为 $e_{-j}\star e_j=e_0$。单位映射将 $\varepsilon(e_j)=1_k$ 送到 $e_0$，所以两边相等，再由线性性得方程对整个同调成立。

</div>

<div data-mb-solution="ch01-sol02" data-mb-for="ch01-ex02">

**解答 1.2。** 若两条路径分别连接 $g$ 到 $g'$ 以及 $h$ 到 $h'$，用同一个时间参数将两条路径逐点群乘，得到从 $gh$ 到 $g'h'$ 的连续路径。因此路径分支可相乘。逐点取逆也送路径到路径，故逆在分支上良定义。结合律、单位和逆元等式从 $G$ 继承，分支集合成为群。

记分支 $P$ 对应的形式基元为 $u_P$。把奇异零单形 $g$ 送到 $u_{[g]}$，得到 $C_0(G;k)$ 到这些基元所张成空间的满射。奇异 $1$-单形的边界是同一分支中两个点的差，这些差都在核里。反过来，一个零链在核里时，它在每个分支上的系数和为零。对它涉及的每个分支任选一点作代表，即可将这一分支中的链写成若干点与该代表之差的线性组合。每个差都是连接这两点的路径的边界，故核正好是边界空间。

由此同构 $H_0(G;k)\cong k[\pi_0^{\mathrm{path}}(G)]$ 将点类识别为分支的基元素。零次外积与群乘法给出 $u_P\star u_Q=u_{PQ}$。对角使 $\Delta(u_P)=u_P\otimes u_P$，而取逆使 $S(u_P)=u_{P^{-1}}$。

</div>

<div data-mb-solution="ch01-sol03" data-mb-for="ch01-ex03">

**解答 1.3。** 对第一个排列，将 $X\times Y$ 看成一个整体，再交换它和 $Z$。类 $a\times b$ 的次数是 $p+q$，所以引理 1.1 给出

$$
(x,y,z)\mapsto(z,x,y)
\quad\text{对应}\quad
(-1)^{r(p+q)}c\times a\times b.
$$

在目标中再交换最后两个因子 $X,Y$，多出 $(-1)^{pq}$。于是完全反转的像为 $(-1)^{pq+pr+qr}c\times b\times a$。两个式子的括号按外积结合律省略。

</div>

<div data-mb-solution="ch01-sol04" data-mb-for="ch01-ex04">

**解答 1.4。** 局部简记 $ab=a\star b$。用兼容等式及两个本原式，有

$$
\begin{aligned}
\Delta(ab)&=ab\otimes1+a\otimes b+(-1)^{pq}b\otimes a+1\otimes ab,\\
\Delta(ba)&=ba\otimes1+b\otimes a+(-1)^{pq}a\otimes b+1\otimes ba.
\end{aligned}
$$

将第二式乘以 $(-1)^{pq}$ 后从第一式减去。两个中间项均消去，因为 $(-1)^{2pq}=1$。若记 $u=ab-(-1)^{pq}ba$，便只剩 $\Delta(u)=u\otimes1+1\otimes u$，证明 $u$ 为本原元。

又因 $S(a)=-a$ 和 $S(b)=-b$，反演公式给出

$$
S(ab)=(-1)^{pq}S(b)S(a)=(-1)^{pq}ba.
$$

</div>

<div data-mb-solution="ch01-sol05" data-mb-for="ch01-ex05">

**解答 1.5。** 各 $P_n$ 连续，且把单位送到单位。$P_0=e\circ p$，所以在正次数送 $a$ 到 $0$。对于 $n\ge0$，逐点有

$$
P_{n+1}=m\circ(\operatorname{id}\times P_n)\circ d.
$$

这等式只用 $gg^n=g^{n+1}$。外积自然性与本原式给出

$$
(P_{n+1})_*(a)
=\mu(\operatorname{id}\otimes(P_n)_*)\Delta(a)
=a\star1+1\star(P_n)_*(a)
=a+(P_n)_*(a).
$$

由归纳得 $(P_n)_*(a)=na$ 对 $n\ge0$ 成立。若 $n=-s<0$，则 $P_n=\nu\circ P_s$，故 $(P_n)_*(a)=sS(a)=-sa$，即 $na$。全程只需 $P_n$ 为连续映射，未用它保持群乘法。

</div>

## 第二章

<div data-mb-solution="ch02-sol01" data-mb-for="ch02-ex01">

**解答 2.1。** $F$ 是环面之间的连续群同态。沿第一个圆因子限制为 $z\mapsto(z^2,z)$，沿第二个圆因子限制为 $w\mapsto(w,w^{-1})$。两坐标投影在 $H_1(T^2;k)$ 中分别读取 $a$ 与 $b$ 的系数，因为它们与相应插入的复合为恒等，与另一个插入的复合为常值。由练习 1.5，圆的 $n$ 次幂映射在一次生成元上乘 $n$。所以

$$
F_*(a)=2a+b,\qquad F_*(b)=a-b.
$$

由群同态的自然性，$F_*$ 保持 Pontryagin 乘法，故

$$
F_*(a\star b)
=(2a+b)\star(a-b)
=-2(a\star b)+(b\star a)
=-3(a\star b).
$$

这里用到了 $a^2=b^2=0$ 与 $b\star a=-a\star b$。若 $k$ 的特征为三，顶次类因此被送到零。

</div>

<div data-mb-solution="ch02-sol02" data-mb-for="ch02-ex02">

**解答 2.2。** 简记相邻字母为 Pontryagin 乘积。三个生成元本原，故展开 $(a\otimes1+1\otimes a)(b\otimes1+1\otimes b)(c\otimes1+1\otimes c)$，其中每个送到右因子的字母越过其后的一个左因子字母就贡献一个负号。由此

$$
\begin{aligned}
\Delta(abc)={}&abc\otimes1+ab\otimes c-ac\otimes b+bc\otimes a\\
&+a\otimes bc-b\otimes ac+c\otimes ab+1\otimes abc .
\end{aligned}
$$

例如 $ac\otimes b$ 的负号来自右因子的 $b$ 越过左因子的 $c$。整个展开中，$a\otimes bc$ 的系数为 $1$，是两端项之外的基元素，因此 $abc$ 不本原。环面反演诱导的同调映射保持乘积，且三个生成元各乘 $-1$，故 $S(abc)=-abc$。

</div>

<div data-mb-solution="ch02-sol03" data-mb-for="ch02-ex03">

**解答 2.3。** 取 $a$ 来自圆的一次生成元、$z$ 来自 $SU(2)$ 的三次生成元。命题 2.1 给出基 $1,a,z,az$，相应次数为 $0,1,3,4$。其中并列表示 Pontryagin 乘积。单位作用如常，乘法满足 $a^2=z^2=0$、$za=-az$，所有含 $az$ 与正次类的乘积均因次数而为零。

由两个因子的余乘和分次兼容性，

$$
\begin{aligned}
\Delta(1)&=1\otimes1,\\
\Delta(a)&=a\otimes1+1\otimes a,\\
\Delta(z)&=z\otimes1+1\otimes z,\\
\Delta(az)&=az\otimes1+a\otimes z-z\otimes a+1\otimes az .
\end{aligned}
$$

一次与三次换位的符号为 $(-1)^3=-1$。反极公式同样给出 $S(az)=(-1)^3S(z)S(a)=-za=az$。上述等式在特征二时仍成立，只需在 $k$ 中解释负号。

</div>

<div data-mb-solution="ch02-sol04" data-mb-for="ch02-ex04">

**解答 2.4。** 写 $a_I=a_{i_1}\star\cdots\star a_{i_q}$，其中 $I=\{i_1<\cdots<i_q\}$。对任意 $i\in I$，展开 $\Delta(a_I)$ 时，出现张量 $a_i\otimes a_{I\setminus\{i\}}$ 的选择只有一个，即把 $a_i$ 放左边、其余因子都放右边。它的系数是某个由重新排列确定的 $+1$ 或 $-1$。对 $I'\ne I$，$\Delta(a_{I'})$ 不可能含同一个基张量，因为两边所用指标的并必须为 $I'$。

若 $u$ 为次数 $q\ge2$ 的非零类，在外代数基中选一个系数非零的 $a_I$，再取 $i\in I$。则在 $\Delta(u)$ 中，$a_i\otimes a_{I\setminus\{i\}}$ 项的系数就是该非零系数乘以单位 $\pm1$，不能消去。两张量因子均为正次，故 $u$ 不本原。一次类都由本原生成元线性组合得到。论证依靠基张量的唯一来源，特征二时 $\pm1$ 化为 $1$ 仍非零。

</div>

<div data-mb-solution="ch02-sol05" data-mb-for="ch02-ex05">

**解答 2.5。** 取 $z\in H_3(G;k)$ 为生成元。由 Künneth 定理，$G\times G$ 的正次同调只在 $3,6$ 出现，其中 $H_3$ 的基为 $z\times1$、$1\times z$，$H_6$ 的基为 $z\times z$。$C_*$ 在第六次为零，因为 $H_6(G;k)=0$。

第一个三次基元素是 $z$ 沿 $g\mapsto(g,e)$ 的像，第二个是沿 $h\mapsto(e,h)$ 的像。$C(g,e)=C(e,h)=e$，所以这两个合成都经由一点空间，而一点空间在三次的同调为零。故 $C_*$ 将两个三次基元素均送到零，其他正次数源群为零，结论成立。

</div>
