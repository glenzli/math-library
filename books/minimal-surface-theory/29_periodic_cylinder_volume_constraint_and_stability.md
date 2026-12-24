# 第二十九章　周期圆柱何时能在同一体积下降低面积

圆柱是定平均曲率曲面，但驻点未必是极小值。把一段圆柱的两个端面周期识别，再允许半径沿轴向或转角起伏，便能问一个明确的问题：在体积不变时，哪一种起伏首先降低面积？二阶变分找出临界长度；恰到临界长度时，还须多算两阶才能分辨。关键是分清三件事：整根变细不满足体积约束，横移轴线虽不改面积却只是换了位置，只有真正改变形状的模式才能说明圆柱是否还能缩小面积。

## 29.1 把体积约束落实到一条真实路径

在 $\mathbb R^2\times(\mathbb R/L\mathbb Z)$ 中取半径 $R>0$ 的圆柱。考察绕这条轴的正半径图 $r(\theta,z)$，角度以 $2\pi$ 为周期，轴向以 $L$ 为周期。积分都在基本矩形 $\Omega=[0,2\pi]\times[0,L]$ 上进行，使用 $d\theta\,dz$。对参数化 $(r\cos\theta,r\sin\theta,z)$ 计算切向量的 Gram 行列式，得
$$
A(r)=\int_\Omega\sqrt{r^2(1+r_z^2)+r_\theta^2},\qquad
V(r)=\frac12\int_\Omega r^2.
\tag{29.1}
$$
没有端盖面积：模型轴向首尾识别。径向速度在圆柱上就是法向幅度。任何光滑的法向速度都可由这类小振幅图给出，因此这不是只允许轴对称变化的计算。

设 $u$ 光滑且实值，记 $\langle f\rangle=(2\pi L)^{-1}\int_\Omega f$。由 (29.1)，一阶体积不变等价于 $\langle u\rangle=0$。反过来，每个这样的 $u$ 都能延拓成真正等体积的路径，例如
$$
r_\epsilon=\sqrt{R^2-\epsilon^2\langle u^2\rangle}+\epsilon u.
$$
小 $\epsilon$ 下半径仍正，且交叉项平均为零，故 $V(r_\epsilon)=V(R)$。这说明零均值约束来自体积，不是任意加上的频率限制。

**命题 29.1（圆柱的受约束二阶变分）。** 对任意等体积光滑路径，以 $u$ 为初速度的面积二阶变分为
$$
Q(u)=\int_\Omega\left(Ru_z^2+\frac{u_\theta^2-u^2}{R}\right),
\qquad \langle u\rangle=0 .
\tag{29.2}
$$

**证明。** 对 $r=R+\epsilon u$，面积一阶项为 $\epsilon\int_\Omega u$，体积一阶项为 $\epsilon R\int_\Omega u$，故 $A-V/R$ 的一阶变分对任意速度为零。展开面积被积式得到
$$
R+\epsilon u+\frac{\epsilon^2}{2}\left(Ru_z^2+\frac{u_\theta^2}{R}\right)+O(\epsilon^3),
$$
其中被开方数的 $u^2$ 项在展开平方根时恰好相消。体积被积式展开为 $R^2/2+\epsilon Ru+\epsilon^2u^2/2$。因此 $A-V/R$ 的二阶导数是 (29.2)。一阶变分为零使二阶导数与路径的二阶加速度无关；在等体积路径上，$A-V/R$ 与 $A$ 相差常数，结论成立。

## 29.2 谁是第一个降低面积的模式

对 $u=\sum_{m,n\in\mathbb Z}c_{m,n}e^{im\theta+2\pi in z/L}$，条件 $\langle u\rangle=0$ 就是 $c_{0,0}=0$。由 Parseval 恒等式，
$$
Q(u)=2\pi L\sum_{(m,n)\ne(0,0)}
\left(R\left(\frac{2\pi n}{L}\right)^2+\frac{m^2-1}{R}\right)|c_{m,n}|^2 .
\tag{29.3}
$$
实值条件把 $(m,n)$ 与 $(-m,-n)$ 的系数配成共轭对。一对非零频率对应实空间的两个方向，不应再乘一次二。

**定理 29.2（周期圆柱的二阶阈值）。** 对零均值扰动，$Q$ 非负当且仅当 $L\le 2\pi R$。负指标为
$$
2\,\#\{n\in\mathbb Z_{>0}: n<L/(2\pi R)\}.
$$
二次型的核（即与所有测试函数的极化配对为零）总含 $\cos\theta,\sin\theta$；另有两个轴向核方向恰发生在 $L/(2\pi R)$ 为正整数时。

**证明。** 若 $|m|\ge2$，(29.3) 的系数严格为正。若 $|m|=1$，除 $n=0$ 外也严格为正；$n=0$ 的两个实模式对应把圆柱轴线横向平移，并不改变面积。余下仅有 $m=0,\ n\ne0$，系数为 $R(2\pi n/L)^2-1/R$，其符号只由 $|n|$ 与 $L/(2\pi R)$ 比较得出。依靠 Fourier 正交性，这些负频率的实空间之和给出负指标，任何维数更大的空间都与其正交补相交，在交集上不可能严格负。核则恰由零系数的模式张成；当已有负方向时，某个 $u$ 满足 $Q(u)=0$ 不足以断定它在核里。

$L>2\pi R$ 时取第一对轴向频率之一，代入等体积路径，有 $A(r_\epsilon)<A(R)$ 对充分小的非零 $\epsilon$ 成立。$L<2\pi R$ 时，除整体横移外所有允许的频率都有正二阶代价。阈值 $2\pi R$ 也是[波状面趋向圆柱时的极限周期](28_rotational_cmc_profiles_and_unduloid_period.md)。

## 29.3 等号处：二阶非负仍不能保证局部最小

设 $L=2\pi R$，用轴对称的等体积试探面
$$
r_\delta(z)=R\,b_\delta\bigl(1+\delta\cos(z/R)\bigr),
\qquad b_\delta=(1+\delta^2/2)^{-1/2},\quad |\delta|<1 .
\tag{29.4}
$$
轴向平均的 $(r_\delta/R)^2$ 是一，所以这条路径精确保持体积，不只保持到二阶。令 $\varphi=z/R$。把 (29.4) 代入面积式，所有乘 $\delta\cos\varphi$ 的项在一个周期内积分为零，因为其余因子只依赖 $\sin^2\varphi$，平移成 $\pi-\varphi$ 时余弦变号。利用 $\sin^2\varphi$ 和 $\sin^4\varphi$ 的周期平均分别为 $1/2,3/8$，得到
$$
\begin{aligned}
\frac{A(r_\delta)}{A(R)}
&=b_\delta\left(1+\frac14 b_\delta^2\delta^2-\frac{3}{64}b_\delta^4\delta^4+O(\delta^6)\right)\\
&=1-\frac{9}{64}\delta^4+O(\delta^6).
\end{aligned}
\tag{29.5}
$$
第一步是对 (29.1) 中 $\sqrt{1+r_z^2}$ 作 Taylor 展开，余项对 $\varphi$ 一致。第二步的二次项相消，四次项为负。因此临界长度下圆柱不是约束局部极小值。二阶阈值只划分负频率从何时出现；没有负频率，并不排除某个核方向在四阶降低面积。

## 习题

[查看本章题解](SOLUTIONS.md#第二十九章)

<div data-mb-exercise="ch29-ex01">

**练习 29.1。** 若 $r_\epsilon=R+\epsilon u+\epsilon^2 v+O(\epsilon^3)$ 精确保持体积，求 $\langle u\rangle,\langle v\rangle$ 满足的关系，并直接用面积展开重得 (29.2)。

</div>

<div data-mb-exercise="ch29-ex02">

**练习 29.2。** 当 $R=1$ 且 $L$ 分别为 $4\pi$、$5\pi$ 时，列出轴向负模态、二次型的核，并算出实负指标和零度。

</div>

<div data-mb-exercise="ch29-ex03">

**练习 29.3。** 将半径 $R$ 的柱体轴心沿横向移动距离 $a$，$|a|<R$。相对原轴，写出其正半径图，求 $a=0$ 处的初速度，并说明为什么这给真正的等体积、等面积路径。

</div>

<div data-mb-exercise="ch29-ex04">

**练习 29.4。** 仍令 $L=2\pi R$，改取 $r_\delta/R=\sqrt{1-\delta^2/2}+\delta\cos(z/R)$。核对体积精确不变，并独立展开面积比至四阶。

</div>

<div data-mb-exercise="ch29-ex05">

**练习 29.5。** 给定任意 $L$，令 $\kappa=2\pi R/L$，用 $r_\delta/R=\sqrt{1-\delta^2/2}+\delta\cos(2\pi z/L)$ 计算面积比的二次和四次系数。说明 $\kappa$ 大于、等于和小于一时，沿这条路径的小扰动分别使面积如何变化。

</div>
