# 第一百五十九章 每降一次乘积目标，只做一个短步校正

如果在每个正乘积目标上都迭代到近乎精确，下一次改变目标时，可以重新开始求解，但前面算出的精度很快就用不上了。短步方法问的是一个较弱却更实用的问题：能否只把各坐标的乘积控制在目标附近，就继续降低目标？关键不是单个坐标的绝对改变量小，而是要用当前两个正变量给方向重新标度。这样，从旧目标切到新目标的误差有一个可算的预算，Newton 的二次项也可以直接扣在预算上。

## 159.1 用正乘积度量离中央路径有多远

设 $n\ge1$，$F(x)=Ax+b$、$A\in\mathbb R^{n\times n}$，$(A+A^T)/2\succeq mI$、$\|A\|\le L$、$0<m\le L$，固定 $\beta\in\mathbb R^n$。原变分不等式在 $C=[0,\infty)^n$ 上求解，等价于 $x_*,y_*=F(x_*)-\beta$ 均非负且 $x_{*j}y_{*j}=0$。以下沿用[第158章](158_positive_primal_dual_newton_fixed_barrier.md)的 $X=\operatorname{diag}(x_i),Y=\operatorname{diag}(y_i)$，$\circ$ 表示逐坐标乘积，范数为欧氏范数。

把正乘积目标写成 $t>0$（前几章的 $\tau^2$）。固定 $0<\theta<1$，定义相对中央邻域

$$
\mathcal N_\theta(t)=\left\{(x,y):x>0,\ y>0,\ y=F(x)-\beta,\
       \|x\circ y-t\mathbf1\|\le\theta t\right\}.
$$

每个坐标的乘积至少 $(1-\theta)t>0$，因为最大坐标误差不超过欧氏误差。该集合非空：第153章的正乘积解取 $\tau=\sqrt t$ 就满足乘积恰为 $t$。不过这个定义不要求当前点必须是该精确解，且未给定能低成本找到这样一个点的独立算法；初始化可以使用第158章经认证的固定尺度校正。

## 159.2 归一化后两个方向不再相互抵消

已知 $(x,y)\in\mathcal N_\theta(t)$，拟取新目标 $t'=(1-\delta)t$，其中 $0<\delta<1$。对新目标用第158章的精确原始–对偶 Newton 方向 $(u,v)$：

$$
Au-v=0,\qquad Yu+Xv=t'\mathbf1-x\circ y.
$$

消去 $v$ 后矩阵是 $A+X^{-1}Y$，强单调下界至少 $m$，所以方向存在且唯一。记 $d_i=\sqrt{x_i y_i}>0$，定义两个标度后的方向

$$
p_i=\sqrt{y_i/x_i}\,u_i,\qquad q_i=\sqrt{x_i/y_i}\,v_i .
$$

第二块方程除以 $d_i$ 得

$$
p_i+q_i=\frac{t'-x_i y_i}{d_i}.
$$

如果只知道和小，两个向量本身可能大且相互抵消；这里第一块方程排除了这一点。因为 $p^Tq=u^Tv=u^TAu\ge m\|u\|^2\ge0$，有

$$
\|p\|^2+\|q\|^2\le\|p+q\|^2
\le \frac{(\theta+\sqrt n\,\delta)^2}{1-\theta}\,t .
$$

第二个不等式使用 $d_i\ge\sqrt{(1-\theta)t}$ 及 $\|t'\mathbf1-x\circ y\|\le\theta t+\sqrt n\delta t$。从而相对步幅有界，逐坐标都满足

$$
\max\left(\frac{|u_i|}{x_i},\frac{|v_i|}{y_i}\right)
=\max(|p_i|,|q_i|)/d_i
\le\frac{\theta+\sqrt n\,\delta}{1-\theta}.
$$

留在正域之后，新乘积残差也很好估计。两个变量取完整步 $(x^+,y^+)=(x+u,y+v)$，则 $y^+=F(x^+)-\beta$，而

$$
x^+\circ y^+-t'\mathbf1=u\circ v=p\circ q.
$$

后一等式来自标度互为倒数。由 $\|p\circ q\|\le\|p\|\|q\|\le(\|p\|^2+\|q\|^2)/2$，二次项可以仅用目标的改变和旧邻域的半径来控制。

## 159.3 一套可重复的短步常数

**定理（一次精确校正维持中央邻域）。** 取 $\theta=1/4$、$\delta=1/(8\sqrt n)$、$t'=(1-\delta)t$。若 $(x,y)\in\mathcal N_{1/4}(t)$，则第159.2节的完整步满足 $(x^+,y^+)\in\mathcal N_{1/4}(t')$，且每一坐标相对步幅绝对值至多 $1/2$。

**证明。** 此时 $\theta+\sqrt n\delta=3/8$、$1-\theta=3/4$，所以相对步幅上界为 $1/2$，严格正性保持。前一节已证平衡等式保持，且新互补误差不超过

$$
\frac{(3/8)^2}{2(3/4)}\, t=\frac3{32}t .
$$

由于 $\delta\le1/8$，新邻域允许的误差 $\theta t'$ 至少为 $7t/32$，所以完整步满足新邻域要求。证毕。

反复应用这个定理，可以从一个认证的初值 $(x^0,y^0)\in\mathcal N_{1/4}(t_0)$ 开始，每一步只解一次线性系统，同时将 $t_k=t_0(1-\delta)^k$ 变到下一尺度。对原解，用强单调性和非负性得

$$
m\|x^k-x_*\|^2\le(x^k-x_*)^T(y^k-y_*)\le (x^k)^Ty^k\le(n+\theta\sqrt n)t_k .
$$

中间一步丢掉两个非负的交叉项，末一步将乘积误差与 $\mathbf1$ 作内积。故给定 $\varepsilon>0$，若 $R=(n+\theta\sqrt n)t_0/(m\varepsilon^2)>1$，充足步数可取 $\lceil 8\sqrt n\,\log R\rceil$，因为 $(1-\delta)^k\le\exp(-k\delta)$；若 $R\le1$，旧点已达到误差证书。该计数只包含外层校正次数，不包含初始化、单次线性系统的求解成本或浮点误差的认证。

## 159.4 一个不靠对称性的两坐标例

令 $A=\begin{pmatrix}1&-2\\2&1\end{pmatrix}$、$b=0$、$\beta=(-2,2)^T$。在 $x=y=(1,1)^T$，因 $Ax-\beta=(1,1)^T$，平衡成立，两个乘积均为 $t=1$。取 $\delta=1/(8\sqrt2)$，当前 $X=Y=I$，所以 $(I+A)u=-\delta (1,1)^T$，解得

$$
u=(-\delta/2,0)^T,\qquad v=Au=(-\delta/2,-\delta)^T .
$$

两组更新分别为 $(1-\delta/2,1)^T$、$(1-\delta/2,1-\delta)^T$。新乘积比目标多了 $(\delta^2/4,0)^T$，其范数小于 $t'/4$。第一个坐标同时改动两个因子，留下二次项；第二个坐标只动一个因子，正好达到新目标。这个推导用的是 $u^TAu\ge0$，而不是假设场来自二次能量。

## 习题

<div data-mb-exercise="ch159-ex01">

保留一般的 $\theta\in(0,1)$ 和 $\delta\in(0,1)$。从第159.2节推导两个显式的充分条件，分别保证完整步保持正性和新乘积残差属于 $\mathcal N_\theta((1-\delta)t)$。说明第159.3节的常数确实同时通过这两项检查。

</div>

<div data-mb-exercise="ch159-ex02">

在一维取 $F(x)=x$、$\beta=0$，从精确中央点 $x=y=\sqrt{t}$ 做目标向 $(1-\delta)t$ 的精确校正。求两个方向、更新后的变量及新乘积误差。再代入 $\delta=1/8$。

</div>

<div data-mb-exercise="ch159-ex03">

将上一题的模型扩展到 $n$ 个相互独立的同样坐标，并从精确中央点启动。若 $\delta>0$ 和 $\theta\in(0,1)$ 都与 $n$ 无关，证明当 $n$ 足够大时，完整步虽正却会离开新相对中央邻域。这个反例能否单独证明一般情形的 $\delta$ 必须为 $O(n^{-1/2})$？

</div>

<div data-mb-exercise="ch159-ex04">

在第159.4节例子中，求原问题的 $x_*,y_*$。说明由短步公式得到的新平衡等式精确成立，并用此例分别比较真实新乘积残差和第159.3节给出的中间估计 $3t/32$。

</div>

<div data-mb-exercise="ch159-ex05">

设 $n=16,m=2,t_0=1$，已通过 $\mathcal N_{1/4}(t_0)$ 初始化。若目标为 $\|x-x_*\|\le1/10$，分别用第159.3节的指数上界和精确几何因子计算足够的外层步数。两者是否相同？

</div>

[本章习题解答](SOLUTIONS.md#第一百五十九章)
