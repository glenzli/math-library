# 第二十章　Lagrange 子空间的 Maslov 绕数与穿越型

一条平面直线转半圈就回到了自己，可选取的单位方向却变成反向。若用单位方向的相位读数，表面上的「闭路」甚至没有闭合。将相位平方便能消去这份选择，并得到对所有 Lagrange 子空间都适用的整数。这个整数又不必等到读完整条闭路才看见：每次遇到一个指定的参考平面，只须量垂直于它的瞬时运动，就能决定这一处给绕数添了多少。

## 20.1　子空间的一份相位不能直接取行列式

在 $\mathbb C^n$ 上用标准实辛型 $\omega(v,w)=\operatorname{Im}(\overline v^{\mathsf T}w)$，故写 $z=q+ip$ 时 $\omega((q,p),(q',p'))=q\cdot p'-p\cdot q'$。记 $\Lambda(n)$ 为所有实 $n$ 维 Lagrange 子空间。若 $L\in\Lambda(n)$，其实正交单位基作为复向量仍为酉正交基，因为 Hermitian 内积的虚部消失。以它们为列得到 $U\in U(n)$，满足 $L=U\mathbb R^n$。两个这样的 $U$ 只差右乘实正交矩阵，于是 $\Lambda(n)=U(n)/O(n)$。

定义
$$
\mathfrak m(L)=(\det U)^2\in S^1 .
\tag{20.1}
$$
右乘 $O(n)$ 可能改变 $\det U$ 的符号，但不改变平方。连续闭路 $L(t)$ 的 **Maslov 指数**是 $\mu(L)=\operatorname{wind}(\mathfrak m\circ L)$，绕数以逆时针为正。该定义保证同伦不变、拼接时相加；若对全部子空间同时左乘一个固定酉矩阵，只给 $\mathfrak m$ 乘一个常数，故不改其绕数。

**命题 20.1。** $\mathfrak m$ 在基本群上给同构 $\pi_1(\Lambda(n))\simeq\mathbb Z$；仅让第一条坐标实线连续转过 $\pi$、其余固定，就给指数 1 的生成元。

**证明。** $\mathfrak m^{-1}(1)$ 的任一代表满足 $\det U=\pm1$；右乘一个行列式为 $-1$ 的正交矩阵可把代表送入 $SU(n)$。故纤维是 $SU(n)/SO(n)$。$\mathfrak m$ 确为局部平凡束：在圆周小弧选 $z$ 的连续平方根，再左乘第一坐标上为该根、其余坐标上为 1 的酉矩阵，即把固定纤维平移到相应纤维。$SU(n)$ 单连通，理由是取酉矩阵第一列给 $SU(n-1)\to SU(n)\to S^{2n-1}$ 的纤维束，局部用正交标架补全并调末列行列式；从 $SU(1)$ 为点及低维球面长正合列归纳。$SO(n)$ 连通，可把实正交矩阵置于旋转块的形式，行列式为 1 时负号实特征可成对并入角为 $\pi$ 的旋转。由 $SO(n)\to SU(n)\to SU(n)/SO(n)$ 的同伦序列，固定纤维连通且单连通，故 $\mathfrak m$ 的基本群同态为同构。最后对 $L(t)=\operatorname{diag}(e^{i\pi t},1,\ldots,1)\mathbb R^n$，其相位平方是 $e^{2\pi i t}$，核对了生成元和正号。

若选沿闭路的连续酉标架 $U(t)$（在区间上总能选到），则 $U(1)=U(0)Q$，其中 $Q\in O(n)$。读连续辐角，行列式的辐角净增为 $\pi\mu(L)$，所以 $\det Q=(-1)^{\mu(L)}$。由此闭路能否保持方向的符号只记录 Maslov 指数的奇偶，并不记录完整整数。

## 20.2　相对指标用无交叉区域封口

固定参考平面 $L_*$。凡与 $L_*$ 横截的 Lagrange 子空间都可沿 $L_*\oplus iL_*$ 写成图 $\{Bv+iv:v\in L_*\}$，其中 $B$ 是 $L_*$ 上的自伴实算子：代入 $\omega$ 即得对称性条件。这片横截区域因此是一个实线性空间的图，特别可缩。

若一条路径 $L:[a,b]\to\Lambda(n)$ 的两端均与 $L_*$ 横截，用上述区域内的任意路径从 $L(b)$ 回到 $L(a)$，定义 $\mu_{L_*}(L)$ 为闭合后的绕数。不同封口同伦，故这个整数不依赖选择。路径同伦时若两端一直横截，可以用图坐标线性插值连续选封口，因此指标不变。本章不在端点不横截时引入半整数约定。

## 20.3　对称酉矩阵如何在穿越时转向

若 $L(t_0)\cap L_*\ne0$，称 $t_0$ 是穿越点。对交空间中的 $v,w$，取 $w(t)\in L(t)$ 的可微延拓，令
$$
\Gamma_{t_0}(v,w)=\omega(v,\dot w(t_0)).
\tag{20.2}
$$
两个延拓之差在 $t_0$ 为零，用可微标架表示后，其导数属于 $L(t_0)$，因而不改右边值。对 $\omega(v(t),w(t))=0$ 求导给交换对称性。若这份实对称型非退化，称此穿越正则；其符号差 $\operatorname{sgn}\Gamma$ 是正方向数减负方向数。

**定理 20.2（穿越计数）。** 若路径可微、两端横截且所有穿越都正则，则
$$
\mu_{L_*}(L)=\sum_{t_0\in(a,b)}\operatorname{sgn}\Gamma_{t_0}.
\tag{20.3}
$$

**证明。** 先由一个固定酉矩阵把 $L_*$ 化成 $\mathbb R^n$；它不改绕数和 $\omega$。用局部酉标架 $L(t)=U(t)\mathbb R^n$，对称酉矩阵 $S(t)=U(t)U(t)^{\mathsf T}$ 不依赖标架，且 $\det S=\mathfrak m(L(t))$。反线性映射 $w\mapsto S(t)\overline w$ 的不动实空间正是 $L(t)$。由于 $\overline S=S^{-1}$，$\ker(S(t_0)-I)$ 在复共轭下不变，它的实部分恰是交空间 $E=L(t_0)\cap\mathbb R^n$，故该复核为 $E_\mathbb C$。

对延拓有 $S(t)\overline{w(t)}=w(t)$。求导并以任意实 $v\in E$ 左乘，得到
$$
v^{\mathsf T}S'(t_0)w
=v^{\mathsf T}(\dot w(t_0)-\overline{\dot w(t_0)})
=2i\,\Gamma_{t_0}(v,w).
\tag{20.4}
$$
这里用了 $v^{\mathsf T}S(t_0)=v^{\mathsf T}$，由对称性与 $S(t_0)v=v$ 得来。取一个仅围住特征值 1 的小复圈，对其内谱作投影：可用围道积分 $(\lambda I-S(t))^{-1}$ 给出可微投影，因为矩阵在圈上可逆。用此投影移动交空间的酉标架并正交化，得到这块谱在移动坐标下的酉矩阵 $S_E(t)$，且 $S_E(t_0)=I$。用靠近单位阵的幂级数定义 $B(t)=-i\log S_E(t)$；谱在单位圆的近 1 弧段，故 $B(t)$ 是 Hermitian，其特征值就是接近零的特征辐角。求导时移动基的贡献抵消（因为 $S_E(t_0)=I$），(20.4) 给 $B'(t_0)=2\Gamma_{t_0}$。于是 $B(t)/(t-t_0)\to2\Gamma_{t_0}$，非退化保证足够近时正负数目稳定，并在两侧按符号翻转。这也说明穿越孤立，紧区间内只有有限个。

闭合路径的无穿越段，取各个谱值的辐角处在 $(0,2\pi)$，用其和读 $\det S$ 的辐角。上面的局部谱计算说明：正方向穿越时，从接近 $2\pi$ 到接近 0，所取辐角跳下 $2\pi$；为保持行列式辐角连续，应加回 $2\pi$。负方向则相反。闭路起止的谱相同，连续辐角的净变化即 $2\pi$ 乘这些符号之和。封口本来不穿越，所以贡献只有 (20.3) 所列各点。更一般的端点约定见 [Robbin–Salamon，《The Maslov Index for Paths》](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/robbsala2.pdf)。

## 习题

<div data-mb-exercise="ch20-ex01">

**练习 20.1。** 在 $n=1$，取 $L(t)=e^{i(\theta_0+k\pi t)}\mathbb R$，$0\le t\le1$、$k\in\mathbb Z$。求闭路的 Maslov 指数与方向标架在终点的符号变化。

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2。** 证明直和闭路的 Maslov 指数可加。对两坐标分别转 $\pi$ 和 $-2\pi$ 的闭路求总指数。

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3。** 在 $\mathbb C$ 取参考实轴，令 $L(t)=\operatorname{span}_{\mathbb R}(1+it)$，$-1\le t\le1$。计算交空间、穿越型与相对指标。

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4。** 对 Lagrange 图 $\{v+iA(t)v\}$（$A(t)$ 实对称）证明相对于实平面的穿越型是 $A'(t_0)$ 在 $\ker A(t_0)$ 的限制；对 $A(t)=\operatorname{diag}(t,-2t,3t)$ 求指标。

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5。** 令 $L(t)=\operatorname{span}_{\mathbb R}(1+it^3)$，$-1\le t\le1$。它的唯一穿越为何不正则？用端点固定同伦计算指标，不用套 (20.3)。

</div>

[查看本章完整题解](SOLUTIONS.md#第二十章)
