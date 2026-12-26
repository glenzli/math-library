# 练习解答

## 第一章　同样的轨迹允许不同的时钟

<div data-mb-solution="pcg01-trace-recovery-solution" data-mb-for="pcg01-trace-recovery">

**1.1　从两个迹认出一形式。** 对 $Y\mapsto A(e_1,Y)$，两列为 $2x e_1$ 和 $e_1+x e_2$，故迹为 $3x$。对 $Y\mapsto A(e_2,Y)$，两列为 $e_1+xe_2$ 和 $2e_2$，故迹为 $3$。因为 $n+1=3$，唯一可能的一形式为 $\alpha=x\,dx+dy$。代入 $\alpha(e_i)e_j+\alpha(e_j)e_i$，三个对称基项均与题给张量匹配，所以两联络射影等价。

</div>

<div data-mb-solution="pcg01-one-dimension-solution" data-mb-for="pcg01-one-dimension">

**1.2　一维中的换参。** 因为在单一基方向有 $A(\partial_x,\partial_x)=2\alpha(\partial_x)\partial_x$，此处 $\alpha=(x/2)\,dx$。沿 $x=t$，换参率满足 $r'/r=t$，故
$$
r(t)=e^{t^2/2},\qquad s(t)=\int_0^t e^{u^2/2}\,du .
$$
任一点 $r>0$，因此它是正向重参数。由于 $r(t)$ 并非常数，$s$ 不是 $t$ 的仿射函数。

</div>

<div data-mb-solution="pcg01-skew-torsion-solution" data-mb-for="pcg01-skew-torsion">

**1.3　只改挠率。** $B(v,v)=0$ 对一切 $v$ 成立，沿任一曲线，$D+B$ 的协变加速度就是 $D$ 的协变加速度。因此仿射参数测地线全相同。新联络的挠率从平直联络的零挠率加上 $B(X,Y)-B(Y,X)=2B(X,Y)$。在 $(\partial_x,\partial_y)$ 上得到 $2\partial_x$，所以挠率不同。

</div>

<div data-mb-solution="pcg01-mixed-direction-solution" data-mb-for="pcg01-mixed-direction">

**1.4　只看两条轴不够。** 因 $A(e_1,e_1)=A(e_2,e_2)=0$，沿任一轴向等速的直线在新联络下仍具零协变加速度。取 $v=e_1+e_2$，则 $A(v,v)=2e_1$，它与 $v$ 不共线。沿这个方向的平直直线在新联络下的加速度不能用换参抵消，因而不是同一射影类。

</div>

<div data-mb-solution="pcg01-common-volume-solution" data-mb-for="pcg01-common-volume">

**1.5　同一份体积形式的限制。** 对 $n$ 形式的协变导数，差值为
$$
\bigl((\widehat\nabla_X-\nabla_X)\mu\bigr)(Y_1,\ldots,Y_n)
=-\sum_i\mu(Y_1,\ldots,A(X,Y_i),\ldots,Y_n).
$$
在一个基 $(e_i)$ 上评价右侧。若把 $A(X,e_i)$ 写成基的线性组合，除 $e_i$ 分量以外都会产生重复的参数，因交替性消失。因此这个和是 $-\operatorname{tr}(A(X,\cdot))\mu(e_1,\ldots,e_n)$。引理 1.1 给迹为 $(n+1)\alpha(X)$，所以得到所求公式。若两联络都使 $\mu$ 平行，则处处有 $\alpha(X)=0$，故差张量为零。

</div>

## 第二章　从欧氏参数换到 Klein 弧参数

<div data-mb-solution="pcg02-constant-clock-solution" data-mb-for="pcg02-constant-clock">

**2.1　同一个一形式，两种方向。** 对 $v=(1,1)$，$\lambda=2$，由命题 2.1 得 $s(t)=(e^{4t}-1)/4$，反解 $t(s)=\log(1+4s)/4$ 的定义域为 $s>-1/4$。对 $v=(0,1)$，$\lambda=0$，所以新旧参数相同，$s(t)=t$。

</div>

<div data-mb-solution="pcg02-constant-curvature-solution" data-mb-for="pcg02-constant-curvature">

**2.2　直线轨迹与非零曲率。** 令 $A_X Z=\alpha(X)Z+\alpha(Z)X$。当 $X,Y,Z$ 都是常向量场时，$[X,Y]=0$，且 $\widehat D_Y Z=A_Y Z$ 仍是常向量场，因此 $R(X,Y)Z=(A_XA_Y-A_YA_X)Z$。写 $A_X=\alpha(X)I+X\otimes\alpha$，标量部分在交换子中相消，而
$$
(X\otimes\alpha)(Y\otimes\alpha)(Z)
=\alpha(Y)\alpha(Z)X.
$$
所以 $R(X,Y)Z=\alpha(Z)\bigl(\alpha(Y)X-\alpha(X)Y\bigr)$。既然 $n\ge2$ 且 $\alpha\ne0$，可以取 $\alpha(X)=1$、$Y\in\ker\alpha$ 非零，并令 $Z=X$。此时 $R(X,Y)X=-Y\ne0$。

</div>

<div data-mb-solution="pcg02-klein-coefficients-solution" data-mb-for="pcg02-klein-coefficients">

**2.3　离原点一点的联络系数。** 在 $(b,0)$，$\rho=1-b^2$，且 $x\cdot\partial_1=b,\ x\cdot\partial_2=0$。度量为
$$
(g_{ij})=\begin{pmatrix}\rho^{-2}&0\\0&\rho^{-1}\end{pmatrix}.
$$
由 $\Gamma^k{}_{ij}=\beta_i\delta^k_j+\beta_j\delta^k_i$，而 $\beta_1=b/\rho$、$\beta_2=0$，只有
$\Gamma^1{}_{11}=2b/\rho$ 和 $\Gamma^2{}_{12}=\Gamma^2{}_{21}=b/\rho$ 非零。

</div>

<div data-mb-solution="pcg02-offcenter-klein-chord-solution" data-mb-for="pcg02-offcenter-klein-chord">

**2.4　离开原点的弦。** $p=(0,1/2)$ 与 $e=(1,0)$ 垂直，所以 $a=\sqrt{1-|p|^2}=\sqrt3/2$。由命题 2.3，
$$
s(t)=\operatorname{artanh}(2t/\sqrt3),\qquad
t(s)=\tfrac{\sqrt3}{2}\tanh s .
$$
双曲正切在每个有限 $s$ 处都严格介于 $-1,1$ 之间。边界位于 $t=\pm\sqrt3/2$，所以两端只能分别在 $s\to\pm\infty$ 时逼近。

</div>

<div data-mb-solution="pcg02-radial-parallel-transport-solution" data-mb-for="pcg02-radial-parallel-transport">

**2.5　直径上的平行移动。** 此处 $\rho=1-t^2$，$\beta(e_1)=t/\rho$、$\beta(W)=ta(t)/\rho$。协变导数为
$$
\nabla^g_{\dot\gamma}W
=\left(a'(t)+\frac{2t}{\rho}a(t)\right)e_1+
b'(t)+\frac{t}{\rho}b(t) .
$$
令两部分为零，并以 $a(0)=a_0$、$b(0)=b_0$ 为初值，得到
$a(t)=\rho a_0$、$b(t)=\sqrt{\rho}\,b_0$。因为径向和横向在该直径上正交，Klein 范数平方为 $\rho^{-2}|a(t)|^2+\rho^{-1}|b(t)|^2=a_0^2+|b_0|^2$，与 $t$ 无关。

</div>
