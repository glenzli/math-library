# 第二十四章　薄条带的厚度不均匀，降到一维后为什么还留着权重

等宽矩形的低频 Neumann 振型在横向几乎不动，看起来就像长方向的一根弦。若条带一头宽一头窄，横向仍然压得很薄，但同样的一维幅度在较宽处占据更多面积，也储存更多能量。于是极限不是普通的区间 Laplace 算子，而是一个带横截面积权重的方程。好处是：用一个定量的截面平均，还可以证明固定阶的误差至多为厚度平方量级。

## 24.1 把变宽的横截面拉成单位高度

设 $h\in C^1([0,L])$ 且 $0<h_{\min}\le h(x)\le h_{\max}$，考虑
$$
\Omega_\epsilon=\{(x,y):0<x<L,\ 0<y<\epsilon h(x)\}
$$
上的纯 Neumann Laplace 算子。记其谱按重数递增为 $0=\lambda_{0,\epsilon}\le\lambda_{1,\epsilon}\le\cdots$；我们使用形式域 $H^1(\Omega_\epsilon)$，不预先要求试探函数满足任何法向导数条件。令 $z=y/(\epsilon h(x))\in(0,1)$，把原函数 $U$ 改记为
$$
u(x,z)=\sqrt\epsilon\, U(x,\epsilon h(x)z).
$$
则原 $L^2$ 范数正等于固定矩形上的加权范数
$$
\|u\|_h^2=\int_0^L\int_0^1 h(x)|u(x,z)|^2\,dz\,dx .
$$
固定物理坐标 $y$ 对 $x$ 求导时，$z_x=-zh'/h$；固定 $x$ 对 $y$ 求导时，$z_y=1/(\epsilon h)$。所以原 Dirichlet 能量改写为
$$
q_\epsilon(u)=
\int_0^L\int_0^1
h(x)\left(
|u_x-\beta u_z|^2+\frac{|u_z|^2}{\epsilon^2 h(x)^2}
\right)\,dz\,dx,\qquad \beta(x,z)=\frac{zh'(x)}{h(x)} .
\tag{24.1}
$$
度量不等于把两项平平直直地平方后相加：上边界的斜率通过 $\beta$ 进入长向导数。对每个固定 $\epsilon>0$，这是两个 Lipschitz 区域间的双向坐标变换，$H^1$ 形式域对应；下面的估计对光滑函数先取得，再由密度推广。

## 24.2 平均引入的两条误差界

对 $u$ 作横截面平均 $v(x)=\int_0^1 u(x,z)\,dz$，把 $v$ 视为固定矩形中与 $z$ 无关的函数。于是 $\|u\|_h^2=\|v\|_h^2+\|u-v\|_h^2$。相应的有效一维二次型与范数为
$$
q_0(v)=\int_0^L h(x)|v'(x)|^2\,dx,\qquad
\|v\|_h^2=\int_0^L h(x)|v(x)|^2\,dx .
$$

**引理 24.1（横向误差和长向能量）。** 对任一 $u$，
$$
\|u-v\|_h^2\le \frac{\epsilon^2 h_{\max}^2}{\pi^2}q_\epsilon(u),\qquad
q_0(v)\le (1+\epsilon^2\|h'\|_\infty^2)\,q_\epsilon(u).
\tag{24.2}
$$

**证明。** 每个 $x$ 上用单位区间的零均值 Neumann Poincaré 不等式，再乘 $h$ 积分。由（24.1）中的横向项，$\int h|u_z|^2\le\epsilon^2 h_{\max}^2q_\epsilon(u)$，给第一个不等式。为比较长向能量，需要保住 $\epsilon^2$ 而不是只作一次三角不等式。在每个 $(x,z)$ 写
$$
u_x=(u_x-\beta u_z)+(\epsilon h\beta)\frac{u_z}{\epsilon h}.
$$
由两分量的 Cauchy–Schwarz，
$$
|u_x|^2\le
(1+\epsilon^2h^2\beta^2)
\left(|u_x-\beta u_z|^2+\frac{|u_z|^2}{\epsilon^2h^2}\right).
$$
其中 $|h\beta|=|zh'|\le\|h'\|_\infty$。又有 $|v'|^2=|\int u_x\,dz|^2\le\int|u_x|^2\,dz$，故乘 $h$ 积分给第二式。若恰取与截面无关的 $u=v(x)$，那么（24.1）直接给 $q_\epsilon(u)=q_0(v)$。

一维有效算子在 $L^2(h\,dx)$ 上为 $-h^{-1}(h v')'$，自然端点条件为 $v'(0)=v'(L)=0$：分部积分给边界通量 $h v'$，因 $h$ 在两端为正，通量为零等于通常 Neumann 条件。记其谱为 $0=\nu_0\le\nu_1\le\cdots$。权重同时进到能量和范数，不能只在其中一处乘 $h$。

## 24.3 固定阶的谱收敛，误差可用厚度平方控制

**定理 24.2（有效谱的双侧界）。** 若 $\epsilon^2h_{\max}^2\nu_k<\pi^2$，则
$$
\frac{1-\epsilon^2 h_{\max}^2\nu_k/\pi^2}{1+\epsilon^2\|h'\|_\infty^2}\,\nu_k
\le \lambda_{k,\epsilon}\le \nu_k .
\tag{24.3}
$$
因此对固定 $k$，$\lambda_{k,\epsilon}$ 在 $\epsilon\downarrow0$ 时趋于 $\nu_k$，误差为 $O_k(\epsilon^2)$。

**证明。** 取一维算子的前 $k+1$ 个特征函数的张成空间，将其中每个函数延伸为与 $z$ 无关。范数和能量都相同，由极小极大原理得 $\lambda_{k,\epsilon}\le\nu_k$。反过来，从薄条带取前 $k+1$ 个特征函数张成的空间 $E_k$ 并拉到固定矩形。在此空间内
$$
q_\epsilon(u)\le\lambda_{k,\epsilon}\|u\|_h^2\le \nu_k\|u\|_h^2 .
$$
令 $v$ 为截面平均。由正交分解和（24.2），
$$
\|v\|_h^2\ge (1-\epsilon^2h_{\max}^2\nu_k/\pi^2)\|u\|_h^2.
$$
括号严格正，故平均映射在这个有限维空间上单射，它的像确有 $k+1$ 维。对这些平均函数用一维极小极大原理及（24.2）的能量上界，得到
$$
\nu_k\le \frac{1+\epsilon^2\|h'\|_\infty^2}{1-\epsilon^2 h_{\max}^2\nu_k/\pi^2}\lambda_{k,\epsilon}.
$$
重排即得下界。

这个结果不要求长厚度变化的坡度很小，只要求它以固定函数 $h$ 随 $\epsilon$ 一起缩放；若另让 $h$ 依赖 $\epsilon$，则常数不一定一致。另外，界只对固定阶或满足所写小量条件的窗口有效，不能把整张二维高能谱都压成一维谱。与上一章一致，足够高的能量能够看见横向变化。

### 一个可直接解的一维例子

令 $h(x)=e^{cx}$，其中 $c\ne0$，在固定长度内它仍正且有上下界。令 $w=e^{cx/2}v$，这把加权 $L^2$ 幺正地送到普通 $L^2$，算子变为 $-w''+c^2 w/4$，边界条件为 $w'-(c/2)w=0$ 于两端。注意两端条件用的是同一个坐标导数 $d/dx$，不是将同一个 Robin 系数直接赋给两端的外导数。除了零模态 $w=e^{cx/2}$，正谱可由这两个端点条件算出；下面习题会核对它们为何不是将普通 Neumann 常数模直接加上一个常势。

## 习题

<div data-mb-exercise="ch24-ex01">

**1.** 对截面无关的试探函数 $u=v(x)$，用原物理条带的积分直接算出范数和能量，与拉回后的 $q_0,\|v\|_h^2$ 核对。对相同的 $v$，若忘了宽度权重，哪部分信息会丢失？

</div>

<div data-mb-exercise="ch24-ex02">

**2.** 设未加权区间的 Neumann 谱为 $\mu_k=(\pi k/L)^2$。证明 $(h_{\min}/h_{\max})\mu_k\le \nu_k\le (h_{\max}/h_{\min})\mu_k$。

</div>

<div data-mb-exercise="ch24-ex03">

**3.** 对 $h=e^{cx}$ 的例子求全套有效谱。对 $c\ne0$，分别检查 $\nu>c^2/4$、$\nu=c^2/4$ 和 $0\le\nu<c^2/4$ 的情况。

</div>

<div data-mb-exercise="ch24-ex04">

**4.** 给第 $k$ 阶一个归一化的薄条带特征函数。证明其拉回函数离截面平均的 $L^2(h\,dx\,dz)$ 距离至多为 $\epsilon h_{\max}\sqrt{\nu_k}/\pi$。若 $k=0$，这个估计说明了什么？

</div>

<div data-mb-exercise="ch24-ex05">

**5.** 将 $h$ 整体乘一个常数 $b>0$。比较有效算子、有效谱及（24.3）中的误差项。为什么这与把原几何薄度从 $\epsilon$ 改成 $b\epsilon$ 相容？

</div>

[本章习题解答](SOLUTIONS.md#第二十四章)
