# 第一章　为什么闭一形式的图像是 Lagrange 子流形

在平面上，给每个点 $(x,y)$ 附上一对数 $(p_x,p_y)$。第一项是沿 $x$ 方向的系数，第二项是沿 $y$ 方向的系数。比如，可以给 $(x,y)$ 配上 $(2xy,x^2)$，也可以配上 $(0,x)$。两条规则都很光滑，都在四维空间里画出一张由 $x,y$ 参数化的曲面。光数自由坐标，看不出它们有什么不同。

换一种测量办法：在曲面的同一点取两个切向量，把它们投到 $(x,p_x)$ 坐标平面，算出所张平行四边形的有向面积；再投到 $(y,p_y)$ 坐标平面，算一次，把两次结果相加。这个和会不会对每一对切向量都等于零？第一张曲面上，两项总能抵消；第二张曲面上，尽管有一个系数恒为零，抵消反而失败了。要解释这个差别，不能只看系数取什么值，还要看它们沿不同方向怎样变化。

## 1.1 一形式的图像在哪里

**定义 1.1（余切丛与一形式的图像）。** 设 $n\geq 1$，$U\subset\mathbb R^n$ 是非空开集，不要求连通。记底点为 $q=(q_1,\ldots,q_n)$。因为 $U$ 是开集，$T_qU=\mathbb R^n$，其对偶空间 $T_q^*U=(\mathbb R^n)^*$ 由作用在切向量上的线性函数组成。这里的余切丛就是
$$
T^*U=U\times(\mathbb R^n)^*,\qquad \pi(q,p)=q.
$$
若 $e_i$ 是第 $i$ 个标准基向量，令 $p_i=p(e_i)$。于是 $(q_1,\ldots,q_n,p_1,\ldots,p_n)$ 是 $T^*U$ 上的坐标，前一组记录底点，后一组记录余切向量。

光滑一形式 $\alpha$ 给每个 $q$ 指定一个余切向量 $\alpha_q$。写作 $\alpha=\sum_{i=1}^n a_i\,dq_i$，意思是 $\alpha_q(u)=\sum_i a_i(q)u_i$，其中各 $a_i:U\to\mathbb R$ 都光滑。定义它的图像映射和图像分别为
$$
s_\alpha:U\longrightarrow T^*U,\qquad s_\alpha(q)=(q,\alpha_q),
\qquad \Gamma_\alpha=s_\alpha(U).
$$

图像保留了底点。即使两个点上的系数完全一样，它们在图像上仍是不同的点。这也是图像的维数不取决于系数变化快慢的原因。

**命题 1.2（图像的维数）。** 对任意正整数 $n$、非空开集 $U\subset\mathbb R^n$ 及其上的光滑一形式 $\alpha$，$\Gamma_\alpha$ 是 $T^*U$ 中的 $n$ 维光滑嵌入子流形。$s_\alpha$ 给出 $U$ 到 $\Gamma_\alpha$ 的微分同胚，逆映射是 $\pi|_{\Gamma_\alpha}$。

**证明。** 在定义 1.1 的坐标中，作光滑坐标变换
$$
\Phi(q,p)=(q,p-\alpha_q).
$$
它的逆是 $(q,p)\mapsto(q,p+\alpha_q)$，也光滑。变换后，$\Gamma_\alpha$ 恰好成为 $U\times\{0\}$：最后 $n$ 个坐标固定为零，前 $n$ 个坐标在开集 $U$ 中自由变化。按嵌入子流形的局部坐标定义，这样的坐标切片是 $n$ 维嵌入子流形。又因为 $\Phi\circ s_\alpha$ 是 $q\mapsto(q,0)$，在切片坐标中 $s_\alpha$ 就由 $q$ 参数化，逆映射正是取出前 $n$ 个坐标，即 $\pi|_{\Gamma_\alpha}$。这个论证也适用于处处为零的一形式。

## 1.2 标准二形式与半维条件

开头的有向面积测量，可以用一个二形式表达。这里的“二”指它接收两个切向量，不是说环境空间只有二维。

**定义 1.3（标准二形式）。** 二形式在每一点给出一个交替双线性函数，并随点光滑变化。两个一形式 $\xi,\zeta$ 的楔积按下式取值：
$$
(\xi\wedge\zeta)(v,w)=\xi(v)\zeta(w)-\xi(w)\zeta(v).
$$
在定义 1.1 的余切丛坐标中，取标准二形式
$$
\omega=\sum_{i=1}^n dq_i\wedge dp_i.
$$
这里的 $dq_i$ 和 $dp_i$ 都是 $T^*U$ 上坐标函数的微分。每一项都是对应坐标平面上的有向面积，顺序是先 $q_i$、后 $p_i$。一个二形式若闭，即外微分为零，且非退化，就称为辛形式。非退化是指：在任一点，若一个切向量和同点的所有切向量配对都得到零，它自己就必须为零。

**命题 1.4（标准二形式是辛形式）。** 设 $n\geq 1$，$U\subset\mathbb R^n$ 是非空开集。定义 1.3 的 $\omega$ 在 $T^*U$ 上闭且非退化。

**证明。** 在开集的坐标 $z$ 中，二形式外微分的坐标规则是对每项 $h\,dz_j\wedge dz_k$ 取 $dh\wedge dz_j\wedge dz_k$，再线性相加。$\omega$ 的各项系数都是常数，故 $d\omega=0$。

在任意一点，写两个切向量为 $(u,a)$ 和 $(v,b)$，其中 $u,v\in\mathbb R^n$，$a,b\in(\mathbb R^n)^*$。定义 1.3 的楔积公式给出
$$
\omega\big((u,a),(v,b)\big)
=\sum_{i=1}^n(u_i b_i-v_i a_i)=b(u)-a(v).
$$
若这个值对所有 $(v,b)$ 都为零，先令 $v=0$，得到 $b(u)=0$ 对所有 $b$ 成立，所以 $u=0$。再令 $b=0$，得到 $a(v)=0$ 对所有 $v$ 成立，所以 $a=0$。这正是所需的非退化性。

**定义 1.5（拉回与 Lagrange 子流形）。** 给定光滑映射 $F:M\to N$ 和 $N$ 上的二形式 $\eta$，其拉回 $F^*\eta$ 是 $M$ 上的二形式。对 $x\in M$ 和 $v,w\in T_xM$，定义
$$
(F^*\eta)_x(v,w)=\eta_{F(x)}(dF_xv,dF_xw).
$$
也就是说，先把两个切向量送到目标空间，再在那里配对。一形式的拉回同样定义，只送一个切向量。

设 $L\subset T^*U$ 是非空光滑嵌入子流形，$\iota:L\hookrightarrow T^*U$ 是包含映射。若 $\dim L=n$ 且 $\iota^*\omega=0$，就称 $L$ 为 **Lagrange 子流形**。第二个条件只要求同一点的任意两个 **沿着 $L$ 的** 切向量配对为零，并不要求整个环境中的二形式为零。

为什么要选一半的维数？如果只想让配对为零，少留几个方向反而更容易。例如，在一维切空间中，任意两个切向量都线性相关。半维条件表达的不是“足够小”，而是“在配对处处为零的前提下，维数已经达到上界”。

**命题 1.6（半维上界）。** 设 $n\geq 1$，$U\subset\mathbb R^n$ 是非空开集，$L\subset T^*U$ 是 $m$ 维非空光滑嵌入子流形。若标准二形式 $\omega$ 在 $L$ 上的拉回为零，则 $m\leq n$。

**证明。** 取 $z\in L$，记 $V=T_z(T^*U)$、$W=T_zL$。考察线性映射 $A:V\to W^*$，其中 $A(v)(w)=\omega_z(v,w)$。由命题 1.4 的非退化性，$v\mapsto\omega_z(v,\cdot)$ 是从 $V$ 到 $V^*$ 的单射；两边维数相同，所以它也是满射。任取 $W$ 上的线性函数，把 $W$ 的一组基补成 $V$ 的基，并规定它在补入的基向量上取零，就将它延拓到了 $V$。因此 $A$ 满射。由秩－零度公式，$\dim\ker A=2n-m$。按定义 1.5，拉回为零意味着 $W\subseteq\ker A$，所以 $m\leq 2n-m$，即 $m\leq n$。

## 1.3 拉回到图像的底坐标

命题 1.2 已经替每张图像数好了维数。剩下的问题是：把图像上的切向量用底坐标表示后，$\omega$ 测量的到底是什么？这里要用到的是系数的一阶导数，而且是把两个方向交换以后所得的差。

**定义 1.7（一形式的外微分与闭性）。** 设 $\alpha=\sum_i a_i\,dq_i$ 是开集 $U\subset\mathbb R^n$ 上的光滑一形式。它的外微分是 $U$ 上的二形式
$$
d\alpha=\sum_{i=1}^n da_i\wedge dq_i
=\sum_{1\leq i<j\leq n}
(\partial_i a_j-\partial_j a_i)\,dq_i\wedge dq_j,
\qquad \partial_i=\frac{\partial}{\partial q_i}.
$$
第二个等号来自展开 $da_i$，再把次序相反的两项合并。若 $d\alpha=0$，称 $\alpha$ 为闭一形式。在坐标切向量 $\partial_i,\partial_j$ 上取值，就能单独读出相应的系数，所以闭性等价于所有 $\partial_i a_j=\partial_j a_i$。

若存在光滑函数 $f:U\to\mathbb R$ 使 $\alpha=df$，就称 $\alpha$ 为正合一形式。正合的一形式必闭：取 $a_i=\partial_i f$，上述系数由 $C^2$ 函数的混合偏导相等定理全部消去。闭性本身只要求这些导数相等，并不要求先找到一个定义在整个 $U$ 上的 $f$。

**定理 1.8（图像拉回公式与 Lagrange 判据）。** 设 $n\geq 1$，$U\subset\mathbb R^n$ 是非空开集，$\alpha$ 是 $U$ 上的光滑一形式。对定义 1.1 的图像映射和定义 1.3 的标准二形式，有以下 $U$ 上的二形式等式：
$$
s_\alpha^*\omega=-d\alpha.
$$
因此，$\Gamma_\alpha$ 是 $T^*U$ 中的 Lagrange 子流形，当且仅当 $\alpha$ 是闭一形式。

**证明。** 沿 $s_\alpha$，底坐标 $q_i$ 仍是 $q_i$，纤维坐标 $p_i$ 则变成 $a_i$。由定义 1.5 的拉回公式和链式法则，
$$
s_\alpha^*(dq_i)=dq_i,\qquad s_\alpha^*(dp_i)=da_i.
$$
把 $d(s_\alpha)_qv$ 和 $d(s_\alpha)_qw$ 代入定义 1.3 的楔积公式，就是先拉回两个一形式、再取楔积。因此
$$
s_\alpha^*\omega
=\sum_{i=1}^n dq_i\wedge da_i
=-\sum_{i=1}^n da_i\wedge dq_i
=-d\alpha,
$$
最后一步用的是定义 1.7。负号来自交换两个一形式的顺序。

由命题 1.2，$\Gamma_\alpha$ 是 $n$ 维的，且 $d(s_\alpha)_q$ 把 $T_qU$ 同构到图像在 $s_\alpha(q)$ 处的切空间。于是，图像上每一对切向量都可以用拉回公式检验。$\omega$ 在图像上的限制为零，当且仅当 $s_\alpha^*\omega=0$。结合半维条件和定义 1.5，这就给出 $\Gamma_\alpha$ 是 Lagrange 子流形当且仅当 $d\alpha=0$。

当 $n=1$ 时，定义 1.7 中没有 $i<j$ 的项。每个光滑一形式都闭，每张图像都是二维余切丛中的 Lagrange 曲线。若允许 $n=0$ 且 $U$ 非空，底空间、余切丛和图像都是一个点，相关形式全为零；零维切空间没有非零向量，非退化条件也成立。

## 1.4 两张曲面为什么不同

**例题 1.9（$d(x^2y)$ 的图像）。** 设 $U\subset\mathbb R^2$ 是任意非空开集。写出 $\alpha=d(x^2y)$ 的图像，判断它是否为 Lagrange 子流形。

**解。** 先计算 $\alpha=2xy\,dx+x^2\,dy$，所以
$$
s_\alpha(x,y)=(x,y,2xy,x^2).
$$
将两个纤维坐标代入 $\omega=dx\wedge dp_x+dy\wedge dp_y$，得到
$$
\begin{aligned}
s_\alpha^*\omega
&=dx\wedge(2y\,dx+2x\,dy)+dy\wedge(2x\,dx)\\
&=2x\,dx\wedge dy-2x\,dx\wedge dy=0.
\end{aligned}
$$
这正是开头的面积抵消。当 $x\ne 0$ 时，两项在坐标切向量对 $(\partial_x,\partial_y)$ 上分别取值 $2x$ 和 $-2x$，并不是各自为零。命题 1.2 给出图像维数为二，故按定义 1.5，图像是 Lagrange 子流形。

**例题 1.10（$x\,dy$ 的图像）。** 设 $U\subset\mathbb R^2$ 是任意非空开集。写出 $\beta=x\,dy$ 的图像，判断它是否为 Lagrange 子流形。

**解。** 这次 $s_\beta(x,y)=(x,y,0,x)$，于是
$$
s_\beta^*\omega=dx\wedge d0+dy\wedge dx=-dx\wedge dy.
$$
沿 $x$、$y$ 的两个图像切向量投到 $(x,p_x)$ 平面时张不出面积；投到 $(y,p_y)$ 平面时依次成为 $(0,1)$、$(1,0)$，有向面积是 $-1$。图像仍是二维的，但拉回在每一点都不为零，所以它不是 Lagrange 子流形。也可直接用定理 1.8 核对：$d(x\,dy)=dx\wedge dy$，恰是上面拉回的相反数。

**反例 1.11（零限制不能代替半维条件）。** 在 $T^*\mathbb R^2$ 中，直线 $C=\{(x,0,0,0):x\in\mathbb R\}$ 上的标准二形式限制为零，但 $C$ 不是 Lagrange 子流形。

**证明。** 这是坐标切片，只有 $x$ 一个自由坐标。任一点的两个切向量都是同一方向的倍数，故交替二形式在这两个向量上的值为零。但 $\dim C=1$，小于环境维数的一半 $2$，不满足定义 1.5。定理 1.8 能只用闭性来检验，正是因为一形式在开集上的图像已经满足半维条件。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1**　设 $U\subset\mathbb R^n$ 是非空开集，$n\geq 1$，$A$ 是实 $n\times n$ 矩阵，$b\in\mathbb R^n$。令 $\alpha=\sum_i(Aq+b)_i\,dq_i$。求 $\Gamma_\alpha$ 是 Lagrange 子流形的充要条件；条件成立时，给出一个满足 $df=\alpha$ 的函数 $f$。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2**　设 $n\geq 1$，$0\leq k\leq n$ 为整数。在 $T^*\mathbb R^n$ 中，令 $L_k$ 由条件 $q_i=0$（$i>k$）和 $p_i=0$（$i\leq k$）给出，下标均取自 $1,\ldots,n$。证明每个 $L_k$ 都是 Lagrange 子流形，并判断哪些 $L_k$ 是某个非空开集上的一形式的图像。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3**　设 $U=I\times J$，其中 $I,J$ 是非空开区间，$\alpha=P\,dx+Q\,dy$ 是 $U$ 上的光滑一形式。假设 $\Gamma_\alpha$ 是 Lagrange 子流形。固定 $(x_0,y_0)\in U$，沿着先从 $(x_0,y_0)$ 到 $(x,y_0)$、再到 $(x,y)$ 的两条线段积分，构造一个函数 $f$，并直接验证 $df=\alpha$。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4**　在 $U=\mathbb R^2\setminus\{(0,0)\}$ 上，令
$$
\gamma=\frac{-y\,dx+x\,dy}{x^2+y^2}.
$$
证明 $\Gamma_\gamma$ 是 Lagrange 子流形，但不存在定义在整个 $U$ 上的光滑函数 $f$ 使 $df=\gamma$。可考察单位圆。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5**　设 $U\subset\mathbb R^n$ 是非空开集，$n\geq 1$，$\beta$ 是 $U$ 上的光滑一形式。定义沿纤维的平移 $\tau_\beta:T^*U\to T^*U$，$\tau_\beta(q,p)=(q,p+\beta_q)$。计算 $\tau_\beta^*\omega$，证明 $\tau_\beta^*\omega=\omega$ 当且仅当 $\beta$ 闭。并说明在此条件下，$\tau_\beta$ 为什么把每张 Lagrange 图像送到另一张 Lagrange 图像。

</div>
