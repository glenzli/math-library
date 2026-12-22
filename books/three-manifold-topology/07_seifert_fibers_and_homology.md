# 第七章　Seifert 纤维化与例外纤维的同调

上一章的圆总由同一个角度参数转一圈，圆与圆之间没有不同的周期。现在把一条圆放在实心环面的芯上，让角度在芯上还没有转足一周便已回到原位，而附近的圆仍要转足一周才能回来。这个变化不破坏三维空间的局部形状，却在环面边界上改变了真正能填盘的那条圈。本章先在一个实心环面内算出这种斜率，再用几份这样的局部模型填回底面的洞。最终得到一张整数矩阵，不仅能判断一阶同调是否有限，还能找出普通纤维在其中的精确阶。

## 7.1 哪条圈是纤维，哪条圈能填盘

本章只讨论底面和纤维方向都可一致选取的闭 Seifert 模型。取 $V=D^2\times S^1$，写点为 $(w,u)$，令 $S^1$ 按
$$
t\cdot(w,u)=(t^\tau w,t^\alpha u),\qquad
\alpha\ge1,\quad \tau\in\mathbb Z,\quad \gcd(\alpha,\tau)=1
\tag{7.1}
$$
作用。圆盘边界圈记 $\mu$（子午线），第二坐标圈记 $\lambda$（经线）。**普通纤维**是无稳定子的轨道；对 $\alpha>1$，芯圆是一条**例外纤维**。稳定子的阶 $\alpha$ 称为它的重数。芯圆作为曲线仍是一个圆，不是 $\alpha$ 个互不相交的圈。

**命题 7.1（局部模型的底盘和边界标记）。** 商空间可用底盘坐标
$$
p(w,u)=w^\alpha u^{-\tau}
\tag{7.2}
$$
表示。在 $w\ne0$ 处圆作用自由，在 $w=0$ 处稳定子是 $\alpha$ 次单位根。给定互素整数 $\alpha,\beta$，其中 $\alpha>0$，取 $\rho,\tau$ 满足 $\alpha\rho+\beta\tau=1$。边界上的正向底圈提升 $c$ 和普通纤维 $h$ 可取为
$$
c=\rho\mu-\beta\lambda,\qquad h=\tau\mu+\alpha\lambda,
\qquad \mu=\alpha c+\beta h.
\tag{7.3}
$$

**证明。** (7.2) 不随 (7.1) 变化，且为满射。在 $w=0$ 的层只有芯圆这个轨道；其稳定子由 $t^\alpha=1$ 决定。在非零层，若 $(w,u),(w',u')$ 的像相同，则 $\omega=w'/w$、$\nu=u'/u$ 都在单位圆，且 $\omega^\alpha=\nu^\tau$。由 $\alpha\rho+\beta\tau=1$，$t=\omega^\beta\nu^\rho$ 满足 $t^\tau=\omega$ 及 $t^\alpha=\nu$。因此每个非零层也是一个轨道；同时令 $\omega=\nu=1$，或直接用互素性，得其稳定子平凡。由紧空间到 Hausdorff 空间的连续双射，诱导商即底盘。非零底点所在的小圆盘上还可以为 $w^\alpha$ 选一个连续根，取 $u=1$ 得局部截面。

在边界上，(7.2) 沿 $\mu,\lambda$ 的度数分别为 $\alpha,-\tau$，故沿 $c$ 的度数为 $1$。按 (7.1) 正转 $t$，得到 $h$。矩阵
$$
Q_{\alpha,\beta}=
\begin{pmatrix}\rho&\tau\\-\beta&\alpha\end{pmatrix}
$$
将 $(c,h)$ 坐标变到 $(\mu,\lambda)$，行列式为 $1$，其逆第一列为 $(\alpha,\beta)^\mathsf T$，这就是最后一个等号。等价地，角度 $\theta,\eta\in\mathbb R/\mathbb Z$ 的边界点 $(c,h)$ 在 $V$ 中是
$$
(w,u)=\bigl(e^{2\pi i(\rho\theta+\tau\eta)},\
e^{2\pi i(-\beta\theta+\alpha\eta)}\bigr).
\tag{7.4}
$$
其底坐标是 $e^{2\pi i\theta}$，转动 $\eta$ 就顺着普通纤维走。若另选整数解 $\rho'=\rho-\beta k,\ \tau'=\tau+\alpha k$，则 $(w,u)\mapsto(wu^k,u)$ 把旧局部模型等变地映到新模型；代入 (7.2) 可见底盘坐标不变，代入 (7.4) 可见相应边界标记也相合。

## 7.2 填多个洞以后，哪些数不会被选截面改变

从 $\Sigma_g$ 剪去 $r\ge1$ 个盘的内部，记余下曲面为 $B$。先用 $B\times S^1$，仍让 $c_i$ 按第 $i$ 个被剪圆盘的正边界方向走，由截面将它提升到乘积块的边界上；$h$ 一律是同一个正纤维方向。给每个边界填入一份 $V_i$，用 (7.4) 识别它的边界与 $(c_i,h)$。从外块看，第 $i$ 份真正填盘的斜率为
$$
\alpha_i c_i+\beta_i h,\qquad
\alpha_i\ge1,\quad \gcd(\alpha_i,\beta_i)=1.
\tag{7.5}
$$
记总空间为 $M$。两边来自圆盘的底边界方向一致，与外块的诱导边界方向相反；因此标准底面方向和纤维方向给 $M$ 整体定向。领圈粘合同第二章，所以 $M$ 是闭连通三维流形。底盘投影拼成 $p:M\to\Sigma_g$，且这里的 $\alpha_i=1$ 只是普通填盘，不产生例外纤维。

**命题 7.2（截面改变与理性 Euler 数）。** 固定这些盘，改用乘积块上的另一个截面，新的标记 $c_i'$ 与系数 $\beta_i'$ 满足
$$
c_i'=c_i+k_i h,\qquad
\beta_i'=\beta_i-\alpha_i k_i,\qquad
\sum_{i=1}^r k_i=0.
\tag{7.6}
$$
所有和为零的 $k_i$ 都可这样实现。故余数 $\beta_i\bmod\alpha_i$ 与
$$
\varepsilon=\sum_{i=1}^r\frac{\beta_i}{\alpha_i}
\tag{7.7}
$$
都不受截面更换影响。称 $\varepsilon$ 为本章约定下的**理性 Euler 数**。

**证明。** 新截面是旧截面乘上 $f:B\to S^1$，取 $k_i=\deg(f|_{c_i})$。引理 6.1 给总和为零及反向实现。将 $c_i=c_i'-k_i h$ 代入同一斜率 (7.5)，得到新的系数，再逐项相加即得不变量。若全部 $\alpha_i=1$，每个局部作用可取 $\tau=0$ 化为乘积；(7.4) 中的盘子午线相对外块转过 $\beta_i$ 圈，故 (6.5) 给 $e(P)=\sum_i\beta_i=\varepsilon$。这项比较也固定了上一章与本章的符号。

若存在 $\alpha_i>1$，$p$ 没有全局截面，即使 $\varepsilon=0$ 仍然如此。事实上，假如该盘上有截面，边界上的截面圈必为 $c_i+k h$，$k\in\mathbb Z$。由 (7.3)，它到 $H_1(V_i;\mathbb Z)$ 的像是 $(-\beta_i+\alpha_i k)[\lambda_i]$，不是零：互素性使 $\alpha_i$ 不能整除 $\beta_i$。可截面圈若能通过盘内的截面延拓，在 $V_i$ 内就是可填盘的圈，矛盾。故全局截面存在当且仅当所有 $\alpha_i=1$ 且 $\varepsilon=0$。这个结论不等于判断是否存在一次碰到一条纤维若干点的曲面，后者是不同问题。

## 7.3 从填盘斜率读整数同调

**定理 7.3（群呈示与整数矩阵）。** 用第六章的把手圈和基点化边界圈，基本群为
$$
\left\langle a_j,b_j,c_i,h\
\middle|\
\begin{array}{l}
h\text{ 与每个生成元交换},\\
\prod_{j=1}^g[a_j,b_j]=c_1\cdots c_r,\\
c_i^{\alpha_i}h^{\beta_i}=1\quad (1\le i\le r)
\end{array}
\right\rangle,
\tag{7.8}
$$
其中 $1\le j\le g$。在 $H_1(M;\mathbb Z)$ 中，把手给自由直和项 $\mathbb Z^{2g}$，其余项为 $\operatorname{coker}(A^\mathsf T)$，其中把关系一行一行列出得到
$$
A=
\begin{pmatrix}
\alpha_1&&0&\beta_1\\
&\ddots&&\vdots\\
0&&\alpha_r&\beta_r\\
1&\cdots&1&0
\end{pmatrix}.
\tag{7.9}
$$
若 $\varepsilon\ne0$，余核为有限群，阶为 $(\prod_i\alpha_i)|\varepsilon|$；若 $\varepsilon=0$，余核的自由秩为 $1$，但仍可能有挠元。令 $L=\operatorname{lcm}(\alpha_1,\ldots,\alpha_r)$，则普通纤维类 $[h]$ 在 $H_1$ 中的阶为 $L|\varepsilon|$（$\varepsilon\ne0$），或无限（$\varepsilon=0$）。

**证明。** 先在 $B\times S^1$ 用 (6.2) 和积群关系。依次粘入实心环面，每步的交集用领圈加厚成与一个环面同伦的空间；从它到新实心环面的基本群映射满射，核恰由子午线生成。van Kampen 因而每次只加入 $c_i^{\alpha_i}h^{\beta_i}=1$ 这条关系，给出 (7.8)。取交换化后把手没有新关系，余下关系是 $\sum_i[c_i]=0$ 以及 $\alpha_i[c_i]+\beta_i[h]=0$，即 (7.9)。用有理数消去底行的前 $r$ 项，最后的右下项为 $-\varepsilon$。故 $\det A=-(\prod_i\alpha_i)\varepsilon$。若 $\varepsilon\ne0$，满秩整数矩阵的余核阶是行列式绝对值；若 $\varepsilon=0$，左上角仍满秩 $r$，得到所说自由秩。

为求 $[h]$ 的阶，须用整数关系。若 $m[h]$ 是关系，用 $n_i$ 倍的第 $i$ 行及 $s$ 倍的末行将其写出。每列 $[c_i]$ 的系数为零，故 $\alpha_i n_i+s=0$，这恰要求 $s$ 为 $L$ 的倍数。最后一列因此为 $m=-s\varepsilon$。每个这样的 $s$ 都确实给整数 $n_i$，所以所有使 $m[h]=0$ 的整数恰组成 $L\varepsilon\mathbb Z$。这给出了精确阶，不能用整个余核的阶代替。

**例题 7.4（没有一阶同调不等于基本群平凡）。** 取底面 $S^2$，三个填盘数据为 $(2,1),(3,1),(5,-4)$。有 $\varepsilon=1/30$，故 $H_1(M;\mathbb Z)=0$。但杀掉 $h$ 后 (7.8) 还给出
$$
\langle c_1,c_2,c_3\mid c_1^2=c_2^3=c_3^5=1,\ c_1c_2c_3=1\rangle .
$$
令 $c_1\mapsto(1\,2)(3\,4)$、$c_2\mapsto(1\,3\,5)$，置换从右到左作用；二者的积是 $(1\,4\,3\,5\,2)$。用这个积的逆作为 $c_3$ 的像便得到一个非平凡的置换表示，无需求出整个像群的阶。于是总空间的基本群不是平凡群；计算同调没有丢掉错误的关系，而是有意丢掉了非交换信息。

关于模型的更广范围、纤维化等价以及非定向底面，可参见 [Hatcher, Notes on Basic 3-Manifold Topology, §2.1](https://pi.math.cornell.edu/~hatcher/3M/3Mfds.pdf#page=33)。本章没有用分类定理，也不从同调或这些数值反推未标记总空间的同胚型。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 对 $(\alpha,\beta)=(5,2)$，分别取两组解 $(\rho,\tau)=(-1,3),(-3,8)$。对第一组写出 $c,h$、子午线和底盘投影；再给出到第二组模型的显式等变同胚，并核对其在边界上把第一组角度式变成第二组角度式。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 三个填盘数据为 $(2,7),(3,-4),(1,2)$。只通过改换外块截面，把前两个 $\beta_i'$ 规范到 $0\le\beta_i'<\alpha_i$。确定新的第三个系数及 $\varepsilon$。能否再把第三个系数同时改成零而保持前两个规范值？

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 取 $g=1$，填盘数据为 $(3,1),(3,1)$。通过整关系消元求 $H_1(M;\mathbb Z)$，并明确普通纤维在挠子群中的阶；再与定理 7.3 两个阶的公式核对。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** $g=0$，四个填盘数据为 $(2,1),(2,1),(2,-1),(2,-1)$。求整数 $H_1$，不能只给秩；说明 $[h]$ 是否有限阶，以及 $p$ 是否存在截面。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 底面取 $S^2$，只填两盘，数据为 $(3,1)$ 与 $(5,2)$。外块于是为环带乘圆。沿环带把第一块子午线送到第二块边界，以第二章的标记确定 $M(p,q)$；把第二块的 Bézout 解由 $(-1,3)$ 换为 $(-3,8)$ 后，重新计算 $q$ 并解释两个答案为何相容。

</div>
