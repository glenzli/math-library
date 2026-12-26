# 第二章　对数面积怎样给出圆周旋转坐标

守恒量把一个初始状态限制在等值线上，接下来要知道等值线有几支，以及一步迭代怎样沿线前进。对两项取对数后，守恒量的等值线变成严格凸函数的水平集。在每一层上，普通弧长仍可能随迭代改变，但用梯度的大小重新给弧长加权，就能找到迭代所保持的度量。沿曲线累计这份权重，得到一个首尾相接的坐标，每次迭代都在这个坐标里前进同样的距离。

## 2.1 每条射线只穿过一层一次

沿用[第一章](01_lyness_recurrence_and_invariant_levels.md)的 $a>0$、$D$、$T_a$、$H_a$。取对数坐标 $u=\log x$、$v=\log y$，在 $\mathbb R^2$ 中，$T_a$ 与映射

$$
F_a(u,v)=(v,\log(a+e^v)-u)
\tag{2.1}
$$

共轭。记守恒函数 $L_a(u,v)=\log H_a(e^u,e^v)$，则

$$
L_a(u,v)=\log(1+e^{-u})+\log(1+e^{-v})+\log(e^u+e^v+a).
\tag{2.2}
$$

由第一章的守恒关系，$L_a\circ F_a=L_a$。对每个 $\ell\in\mathbb R$，以 $\Gamma_\ell=\{p\in\mathbb R^2:L_a(p)=\ell\}$ 表示它的等值集。

<a id="lyness-strictly-convex-logarithmic-levels"></a>

**定理 2.1（正则等值线）。** $L_a$ 的 Hessian 在每点正定，且每个次水平集 $\{L_a\le \ell\}$ 紧致。唯一的临界点是 $p_\star=(\log r_a,\log r_a)$，它也是唯一极小点。对每个 $\ell>L_a(p_\star)$，$\Gamma_\ell$ 是一条正则光滑闭曲线，且从 $p_\star$ 出发的每条射线恰好与它相交一次。

**证明。** 令 $g(s)=\log(1+e^{-s})$，则 $g''(s)=e^s/(1+e^s)^2>0$。故式 (2.2) 中前两项的 Hessian 之和是正定对角矩阵。对最后一项，取方向 $\xi=(\xi_1,\xi_2)$，令 $w_1=e^u/(e^u+e^v+a)$、$w_2=e^v/(e^u+e^v+a)$，余下概率 $w_0=1-w_1-w_2$。其二阶方向导数是

$$
w_1\xi_1^2+w_2\xi_2^2-(w_1\xi_1+w_2\xi_2)^2.
$$

这是赋权 $w_0,w_1,w_2$ 的三个数 $0,\xi_1,\xi_2$ 的方差，故非负。相加得到 Hessian 正定。

若 $L_a\le \ell$，相应正实坐标被第一章的不等式限制在 $[a e^{-\ell},e^\ell]^2$，因此次水平集闭且有界。选取一个非空次水平集，在其中取最小值得到全局极小点，且梯度在该点为零。沿连接任意两点的直线，方向导数严格增加，所以两个不同点的梯度不可能同时为零。由于 $F_a$ 保持 $L_a$，它必须固定唯一极小点。第一章的固定点计算给出 $p_\star$。

令 $e(\theta)=(\cos\theta,\sin\theta)$。沿每条射线 $p_\star+r e(\theta)$，函数 $r\mapsto L_a(p_\star+r e(\theta))$ 的导数从零开始，受正的二阶导数控制，对 $r>0$ 严格为正。由次水平集紧致，此函数随 $r$ 趋于无穷而趋于无穷。因此对给定 $\ell>L_a(p_\star)$ 恰有一个 $r=r_\ell(\theta)>0$ 使它取值 $\ell$。

为核对参数化的光滑性，写 $G(r,\theta)=L_a(p_\star+r e(\theta))$。当 $\theta$ 变动时，$r_\ell(\theta)$ 保持有界。若 $\theta_n\to\theta$，任何收敛的半径子列，由 $G$ 的连续性都只能趋于唯一解 $r_\ell(\theta)$，故半径函数连续。将 $G(r_\ell(\theta+h),\theta+h)-G(r_\ell(\theta),\theta)$ 的零差拆成先改变半径、再改变角度两项，在半径差上应用一元平均值定理后取极限，给出

$$
r_\ell'(\theta)=
-\frac{\partial_\theta G(r_\ell(\theta),\theta)}
{\partial_rG(r_\ell(\theta),\theta)} .
$$

分母严格为正。右端连续，随后反复求导得到光滑性。于是 $\gamma_\ell(\theta)=p_\star+r_\ell(\theta)e(\theta)$ 给出整条等值线。不同方向的射线除 $p_\star$ 外不相交，所以它在模 $2\pi$ 意义下单射，且

$$
|\gamma_\ell'(\theta)|^2=r_\ell'(\theta)^2+r_\ell(\theta)^2>0 .
$$

因此它是一条正则光滑闭曲线。$\square$

例如 $a=2$ 时，固定点在实坐标中是 $(2,2)$，守恒量为 $27/2$。第一章从 $(1,2)$ 起步的轨道守恒量为 $15>27/2$，所以它位于用 $\ell=\log 15$ 标记的这一条闭曲线上。极小值本身对应单独一个点。

## 2.2 从平面的保面积式读出线上坐标

对式 (2.1) 求微分矩阵，得

$$
DF_a(u,v)=
\begin{pmatrix}
0&1\\
-1&e^v/(a+e^v)
\end{pmatrix},\qquad \det DF_a(u,v)=1.
\tag{2.3}
$$

$F_a$ 是通过对数坐标得到的光滑可逆映射，由式 (2.3) 和变量换元，对数坐标上的面积保持。要从面积得到等值线上的量，还要用到同一函数 $L_a$ 被保持。记

$$
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
X(p)=J\nabla L_a(p).
$$

在任何正则等值线上，$X$ 是处处非零的切向量场，方向与参数化 $\gamma_\ell$ 的增角方向一致。因为 $\nabla L_a\cdot e>0$，$X$ 在 $J e$ 方向上的分量为正，而 $\gamma_\ell'$ 在这一方向上的分量为 $r_\ell>0$。

<a id="lyness-area-to-weighted-arclength"></a>

**命题 2.2（守恒线上的弧长密度）。** 在任一 $\ell>L_a(p_\star)$ 的等值线 $\Gamma_\ell$ 上，$F_a$ 保持其所定的方向，以及弧长密度

$$
d\mu_\ell(p)=\frac{ds(p)}{|\nabla L_a(p)|},
\tag{2.4}
$$

其中 $ds$ 为普通欧氏弧长。

**证明。** 链式法则和 $L_a\circ F_a=L_a$ 给出

$$
DF_a(p)^{\mathsf T}\nabla L_a(F_a(p))=\nabla L_a(p).
$$

对任意实 $2\times2$ 矩阵 $B$，直接乘法给出 $B J B^{\mathsf T}=(\det B)J$。在 $B=DF_a(p)$ 时，式 (2.3) 因而推出

$$
DF_a(p)X(p)
=DF_a(p)JDF_a(p)^{\mathsf T}\nabla L_a(F_a(p))
=X(F_a(p)).
\tag{2.5}
$$

若切向量 $w$ 写成 $w=cX(p)$，其像为 $cX(F_a(p))$。因此正向切向量仍为正向，而且

$$
\frac{|DF_a(p)w|}{|\nabla L_a(F_a(p))|}
=|c|=\frac{|w|}{|\nabla L_a(p)|}.
$$

把这一等式用于任一光滑弧的参数导数并积分，便得到弧的 $d\mu_\ell$ 长度保持。$\square$

普通弧长确实可以改变。取 $a=1$，对数坐标中的点 $p=(0,0)$ 被送到 $F_a(p)=(0,\log2)$。式 (2.2) 给出这两处的梯度分别为 $(-1/6,-1/6)$ 与 $(-1/4,1/6)$。由式 (2.5)，单位切向量经过微分的长度为两个梯度范数的比，即 $\sqrt{13/8}>1$。式 (2.4) 中梯度的分母恰好抵消了这次伸长。

<a id="lyness-rotation-on-regular-levels"></a>

**定理 2.3（以加权弧长表示的圆周旋转）。** 对每个 $\ell>L_a(p_\star)$，存在一个把 $\Gamma_\ell$ 映到 $\mathbb R/\mathbb Z$ 的光滑可逆坐标 $s_\ell$，以及 $\omega_\ell\in\mathbb R/\mathbb Z$，使

$$
s_\ell(F_a(p))=s_\ell(p)+\omega_\ell
\quad(p\in\Gamma_\ell).
$$

若 $\omega_\ell$ 是既约的有理数类 $m/q$，则该层所有状态的最小正周期均为 $q$。若 $\omega_\ell$ 无理，该层没有周期状态。

**证明。** 按正向沿 $\Gamma_\ell$ 绕一圈，用式 (2.4) 算得总长 $B_\ell\in(0,\infty)$。它有限且为正，因为正则曲线紧致，梯度的范数有正的最小值。固定参考点 $p_0$，将从 $p_0$ 沿正向到 $p$ 的加权弧长除以 $B_\ell$，模 $1$ 后就是 $s_\ell(p)$。在光滑参数 $\theta$ 上，这一长度的导数为

$$
\frac{|\gamma_\ell'(\theta)|}{B_\ell|\nabla L_a(\gamma_\ell(\theta))|}>0 ,
$$

一圈总增量为 $1$，所以它是光滑可逆的圆周坐标。命题 2.2 表明任意两个点间的正向加权长度在 $F_a$ 下保持，于是 $s_\ell(F_a(p))-s_\ell(F_a(p_0))=s_\ell(p)-s_\ell(p_0)$ 模 $1$。取 $\omega_\ell=s_\ell(F_a(p_0))-s_\ell(p_0)$ 就得到旋转式。迭代 $n$ 步返回当且仅当 $n\omega_\ell=0$ 模 $1$，给出最后两条结论。$\square$

当 $a=1$ 时，任何非极小层上的点都由第一章证明恰是五周期。因而这一层的 $\omega_\ell$ 必是分母为 $5$ 的约分后角度。一般参数下，上面的构造给出可用于计算角度的弧长比。它的值由所选的等值线和实际一步所跨的弧共同决定。

## 习题

<div data-mb-exercise="lyness-02-weighted-plane-area">

**2.1** 在原正实坐标中，令 $z=(a+y)/x$，求 $DT_a(x,y)$ 的行列式。证明面积密度 $dx\,dy/(xy)$ 在 $T_a$ 下保持，并用 $a=2,(x,y)=(1,1)$ 检查普通面积的局部伸缩。

</div>

<div data-mb-exercise="lyness-02-equilibrium-hessian">

**2.2** 设 $r=r_a$，在 $p_\star=(\log r,\log r)$ 处计算 $L_a$ 的 Hessian。沿方向 $(1,1)$ 和 $(1,-1)$ 分别求对应特征值。

</div>

<div data-mb-exercise="lyness-02-linearized-step">

**2.3** 计算 $DF_a(p_\star)$ 的特征多项式，证明两个复特征值都在单位圆上，写出它们的实部。这里所算的是固定点处的微分。

</div>

<div data-mb-exercise="lyness-02-period-denominator">

**2.4** 对 $a=1$ 的任一正则等值线，用五步返回证明 $\omega_\ell$ 在 $[0,1)$ 中必须属于一个四元素集合。再利用初值 $(1,2)$ 的五步状态相对固定点的角度次序，算出它所在层的具体角度。

</div>

<div data-mb-exercise="lyness-02-dense-irrational-level">

**2.5** 设某条正则等值线的 $\omega_\ell$ 无理。用鸽巢原理证明，任意状态的双向轨道在该等值线上稠密。只需在圆周坐标中说明轨道对任意 $\varepsilon>0$ 都能进入每段长度超过 $\varepsilon$ 的弧。

</div>
