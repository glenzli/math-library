# 第七十九章　从 Airy 预解算子到 Painlevé II：Tracy–Widom 分布的非线性方程

边缘分布 $F_2$ 的 Fredholm 行列式表示包含无穷维算子，却可以转化为一个标量非线性常微分方程。其秘诀是把半线端点平移进核变量：端点微分会将 Airy 核变成一个秩一算子；而核的分部积分公式给坐标乘法与预解算子的交换关系。这些低秩恒等式使几个辅助内积与边界值构成封闭的微分系统，继而消元得到 Painlevé II 方程。我们还会证明 Fredholm 行列式的对数导数与该解的平方之间的精确关系，以及它在正无穷处的 Airy 边界行为。上一章的全轴正性证明保证了所有这些量在任意有限实端点都良定义。

## 79.1 Airy 方程、端点微分和预解量

Airy 函数的竖直线积分可以对 $x$ 求两次导数，并对积分变量 $w$ 作积分分部。因为
$$
 \frac{d}{dw}e^{w^3/3-xw}=(w^2-x)e^{w^3/3-xw},
$$
竖直积分端点项由高斯衰减消失，所以
$$
 \operatorname{Ai}''(x)=x\operatorname{Ai}(x).
$$
在固定空间 $L^2([0,\infty))$ 使用[上一章的平移核](78_airy_transform_trace_class_and_positive_fredholm_determinant.md)：
$$
 a(x)=a_s(x)=\operatorname{Ai}(s+x),\quad
 b(x)=a_s'(x)=\operatorname{Ai}'(s+x),\quad
 K_s=\int_s^\infty a_v\otimes a_v\,dv .
$$
记 $L_s=(I-K_s)^{-1}$，定义
$$
 Q=L_s a,\qquad P=L_s b,\qquad
 q(s)=Q(0),\quad p(s)=P(0),\quad
 u(s)=\langle a,Q\rangle,\quad v(s)=\langle b,Q\rangle .
$$
$L_s$ 自伴随，所以 $v=\langle a,P\rangle$。这里 $Q,P$ 是随端点 $s$ 变化的函数，$q,p,u,v$ 为标量。由于 $K_s$ 迹范数可微且
$$
 \partial_s K_s=-a\otimes a,
$$
其逆算子可微，满足
$$
 \partial_s L_s=L_s(\partial_s K_s)L_s=-Q\otimes Q.
$$
又 $\partial_s a=b$，故
$$
 \partial_s Q=P-uQ,\qquad u'=2v-u^2.
$$
这些等式可先在 $L^2$ 中求导。端点值亦合法：由积分方程 $Q=a+K_s Q$、$P=b+K_s P$，核及其各必要导数在任意有界 $s$ 范围具有关于正半轴的统一指数主控，故 $Q,P$ 可选择光滑且指数衰减的代表。对固定 $x$ 的核行是 $L^2$ 向量，其 $s$ 导数在 $L^2$ 中连续，微分积分方程因此也在固定点（特别是零点）成立。

## 79.2 两种交换关系与预解算子的微分恒等式

令 $M$ 为坐标乘法 $(Mf)(x)=xf(x)$。由 Airy 方程对积分变量求导，
$$
 \frac{d}{dz}
 [\operatorname{Ai}'(s+x+z)\operatorname{Ai}(s+y+z)
  -\operatorname{Ai}(s+x+z)\operatorname{Ai}'(s+y+z)]
 =(x-y)\operatorname{Ai}(s+x+z)\operatorname{Ai}(s+y+z).
$$
积分至无穷并使用指数衰减得到
$$
 (x-y)K_s(x,y)=a(x)b(y)-b(x)a(y).
$$
即交换关系 $[M,K_s]=a\otimes b-b\otimes a$。这个关系以及下面的运算可在指数衰减光滑代表上直接以积分核验证，无须假定坐标乘法在整个 $L^2$ 上有界。

由 $Q=a+K_sQ$，
$$
 (I-K_s)MQ=Ma+[M,K_s]Q=Ma+v a-u b.
$$
作用 $L_s$ 后得到 $L_s Ma=MQ-vQ+uP$。另一方面 $\partial_s b=(s+M)a$，故
$$
 \partial_s P=-vQ+L_s(s+M)a=(s+M)Q-2vQ+uP .
$$
在零点得到
$$
 q'=p-uq,\qquad p'=s q-2v q+up.
$$

为了消去内积量，再使用空间导数 $D_x=d/dx$。核定义直接给
$(\partial_x+\partial_y)K_s(x,y)=-a(x)a(y)$。
对光滑指数衰减函数 $f$ 分部积分，记 $K_0(x)=K_s(x,0)$，则
$$
 [D_x,K_s]f=-a\langle a,f\rangle+K_0 f(0).
$$
这里第二项来自半线的零边界；无穷远边界为零。对 $Q=a+K_sQ$ 作空间求导，整理得
$$
 D_xQ=P-uQ+q\,L_sK_0 .
$$
并且 $\langle a,L_sK_0\rangle=\langle Q,K_0\rangle=q-a(0)$，最后一等式来自在 $x=0$ 处的 $Q=a+K_sQ$。将 $\partial_x(aQ)$ 自零积到无穷（无穷端边界为零），得到
$$
\begin{aligned}
 -a(0)q
 &=\langle b,Q\rangle+\langle a,D_xQ\rangle\\
 &=2v-u^2+q(q-a(0)).
\end{aligned}
$$
整理即
$$
 u^2-2v=q^2,\qquad u'=-q^2.
$$
代入 $q',p'$ 的方程并求导消元：
$$
\begin{aligned}
 q''&=p'-u'q-uq'\\
 &=sq-2vq+up+q^3-u(p-uq)\\
 &=sq+q^3+(u^2-2v)q=sq+2q^3.
\end{aligned}
$$
因此边界值 $q$ 满足 Painlevé II 方程
$$
 \boxed{q''(s)=s\,q(s)+2q(s)^3.}
$$

## 79.3 Fredholm 对数导数及正无穷边界

由上一章，$K_s$ 是迹类且 $\|K_s\|<1$，因此
$$
 \log F_2(s)=-\sum_{j\ge1}\frac{\operatorname{Tr}K_s^j}{j}.
$$
这是特征值的对数乘积展开，局部一致收敛；因为 $s$ 的有限邻域内 $\|K_s\|$ 一致小于一，迹范数和迹范数导数有界。逐项求导，利用迹的循环性，得到
$$
 \frac{d}{ds}\log F_2(s)
 =-\operatorname{Tr}(L_s\partial_s K_s)
 =\langle a,L_s a\rangle=u(s).
$$
这里用的秩一迹恒等式是 $\operatorname{Tr}(Q\otimes a)=\langle a,Q\rangle$。结合 $u'=-q^2$ 和 $F_2(s)\to1$ 当 $s\to+\infty$，可以恢复分布函数。

为给出所构造 $q$ 的边界特征，先在 Airy 函数的竖直线积分选择实部 $\sqrt s$（$s>0$），代入 $w=\sqrt s+iv$ 得
$$
 \operatorname{Ai}(s)
 =\frac{e^{-2s^{3/2}/3}}{2\pi}
  \int_{\mathbb R}e^{-\sqrt s\,v^2}e^{-iv^3/3}\,dv.
$$
置 $v=s^{-1/4}z$，由高斯主控及支配收敛，
$$
 \operatorname{Ai}(s)\sim
 \frac1{2\sqrt\pi}s^{-1/4}e^{-2s^{3/2}/3}
 \quad(s\to+\infty).
$$
同一积分界及 $x\ge0$ 时 $(s+x)^{3/2}\ge s^{3/2}+(3/2)\sqrt s\,x$ 给
$$
 |\operatorname{Ai}(s+x)|\le C A(s)e^{-\sqrt s\,x},
 \qquad A(s)=s^{-1/4}e^{-2s^{3/2}/3}.
$$
故 $\|a_s\|_2=O(A(s)s^{-1/4})$。由核积分可知 $\|K_s\|\to0$（事实上核的迹也趋零），所以 $L_s$ 在 $s$ 足够大时的范数一致有界。再由上述衰减界，
$$
 |K_s(0,y)|\le C' A(s)^2 s^{-1/2}e^{-\sqrt s\,y},
 \quad \|K_s(0,\cdot)\|_2=O(A(s)^2 s^{-3/4}).
$$
使用积分方程 $Q(0)=a_s(0)+(K_sQ)(0)$ 及 Cauchy–Schwarz，得差值
$$
 |q(s)-\operatorname{Ai}(s)|
 \le\|K_s(0,\cdot)\|_2\|Q\|_2
 =O(A(s)^3/s)=o(A(s)).
$$
因此 $q(s)\sim\operatorname{Ai}(s)$ 当 $s\to+\infty$，并且 $u(s)=\langle a,Q\rangle\to0$。由 $u'=-q^2$，得 $u(s)=\int_s^\infty q(x)^2\,dx$，再积分 $\log F_2$ 的导数（其上端极限为零）并用非负被积函数的 Tonelli 定理，就得到
$$
 \boxed{\displaystyle
 F_2(s)=\exp\left(-\int_s^\infty (x-s)q(x)^2\,dx\right),
 \quad q''=sq+2q^3,\quad q(s)\sim\operatorname{Ai}(s).}
$$
该公式构造的是从 Airy 预解算子读出的整个实轴上的特定 Painlevé II 解（通常与 Hastings–McLeod 边界条件相联系）。这里已经证明此解满足方程、边界条件及分布公式，但并未额外证明非线性方程在所有允许解中具有唯一的这一边界解。

## 习题

<div data-mb-exercise="ch79-ex01">

利用 Airy 函数的竖直线积分证明 $\operatorname{Ai}''(x)=x\operatorname{Ai}(x)$，明确说明分部积分的无穷远端点项为什么消失。

</div>

<div data-mb-exercise="ch79-ex02">

从 $L_s=(I-K_s)^{-1}$ 与 $\partial_sK_s=-a\otimes a$ 出发，逐项推导 $\partial_s L_s=-Q\otimes Q$、$\partial_s Q=P-uQ$ 以及 $u'=2v-u^2$。

</div>

<div data-mb-exercise="ch79-ex03">

利用 Airy 方程推导 $(x-y)K_s(x,y)=a(x)b(y)-b(x)a(y)$，再说明 $L_s M a=MQ-vQ+uP$ 为什么成立。

</div>

<div data-mb-exercise="ch79-ex04">

从空间导数交换关系 $[D_x,K_s]f=-a\langle a,f\rangle+K_0 f(0)$ 出发，推导 $u^2-2v=q^2$，再结合 $q',p',u'$ 消元得 Painlevé II。

</div>

<div data-mb-exercise="ch79-ex05">

已知 $\frac{d}{ds}\log F_2(s)=u(s)$、$u'(s)=-q(s)^2$，且 $u(+\infty)=0,F_2(+\infty)=1$，推导
$F_2(s)=\exp(-\int_s^\infty(x-s)q(x)^2dx)$。解释为何交换两重积分合法。

</div>
