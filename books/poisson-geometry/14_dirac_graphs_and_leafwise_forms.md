# 第十四章　把一个速度和一张一形式放在一起

在辛流形上，一个速度唯一决定相应的一形式；在一般 Poisson 流形上，反而是一形式决定速度，而且非零一形式也可能不给速度。若执意把两者都写成从切空间到余切空间的映射，秩退化时就会漏掉一部分信息。这里不先指定哪个量是输入，而记录允许同时出现的速度和一形式。一个配对条件负责表达反对称性，另一个微分条件负责检验这些数据能否来自真正的几何结构。这样既能容纳前面的 Poisson 括号，也能容纳有核的闭二形式。

## 14.1 反对称性在两个空间的直和里

对光滑 $n$ 维流形 $M$，在 $TM\oplus T^*M$ 上使用对称配对
$$
\langle (X,\alpha),(Y,\beta)\rangle=\alpha(Y)+\beta(X).
\tag{14.1}
$$
它无核：若一个元素和所有 $(Y,0)$、$(0,\beta)$ 都配对为零，则两个分量都为零。若一个 $n$ 维子空间内的配对恒为零，就称它为**极大各向同性子空间**。其正交补因无核配对的维数公式也为 $n$ 维，正好等于它本身，不能再加入新方向而保持配对为零。一个光滑秩 $n$ 子丛若在每个点都有这个性质，称它为极大各向同性子丛。

为把切向量的 Lie 括号与一形式的微分放进同一个运算，定义未扭曲的 **Dorfman 括号**
$$
[(X,\alpha),(Y,\beta)]_{\rm D}
=\bigl([X,Y],\mathcal L_X\beta-\iota_Yd\alpha\bigr).
\tag{14.2}
$$
一般截面上的此运算不反对称，但由 Cartan 公式可核对
$[a,b]_{\rm D}+[b,a]_{\rm D}=(0,d\langle a,b\rangle)$，在各向同性子丛的截面上右边为零。若极大各向同性子丛 $L$ 的光滑局部截面对 (14.2) 封闭，称 $L$ 为 **Dirac 结构**。此处的“封闭”指取括号后仍是 $L$ 的截面，不是指每个纤维各自有一个独立括号；(14.2) 会对系数求导。背景可参见 [Courant 的原始论文](https://empg.maths.ed.ac.uk/Activities/GCY/Courant.pdf)。

## 14.2 两种图，两种可积性检验

沿用[第六章](06_cotangent_lie_algebroid_and_isotropy.md)的符号：由双向量 $\pi$ 定义 $\rho:T^*M\to TM$，约定 $\beta(\rho\alpha)=\pi(\alpha,\beta)$，所以 $X_f=\rho(df)$ 确实满足 $X_f(g)=\{f,g\}$。对二形式 $\omega$ 则使用图 $(X,-\iota_X\omega)$，从而与第二章的辛叶约定 $\iota_{X_f}\omega=-df$ 一致。

**命题 14.1（图的判据）。** $L_\pi=\{(\rho\alpha,\alpha)\}$ 以及 $L_\omega=\{(X,-\iota_X\omega)\}$ 都是极大各向同性子丛。前者是 Dirac 结构当且仅当 $\pi$ 定义 Poisson 括号；后者是 Dirac 结构当且仅当 $d\omega=0$，不要求 $\omega$ 非退化。

**证明。** 两个图分别通过余切投影、切投影与秩 $n$ 的丛同构。图内两元素的配对分别是 $\pi(\alpha,\beta)+\pi(\beta,\alpha)$ 和 $-\omega(X,Y)-\omega(Y,X)$，均为零。

在 $L_\pi$ 上，恰当形式对应的两截面括起来是
$$
[(X_f,df),(X_g,dg)]_{\rm D}=([X_f,X_g],d(X_f g)).
$$
若封闭，则 $[X_f,X_g]=X_{\{f,g\}}$。对第三个函数 $h$ 作用，这恰是 Jacobi 恒等式。反向若有 Jacobi，这对所有 $f,g$ 成立。还须从坐标微分的图截面推广到所有截面：对 $a=(X,\alpha),b=(Y,\beta)$ 及光滑函数 $h,k$，直接用乘积法则在 (14.2) 中得到
$$
[ha,kb]_{\rm D}
=hk[a,b]_{\rm D}+h(Xk)b-k(Yh)a+k\langle a,b\rangle(0,dh).
\tag{14.3}
$$
最后一项在 $L_\pi$ 上消失，其余要检查的只是坐标一形式 $dx_j$ 对应的各个基本截面；它们已由恰当形式的计算处理。

在 $L_\omega$ 上用 $\mathcal L_X\iota_Y-\iota_Y\mathcal L_X=\iota_{[X,Y]}$，再用 Cartan 公式，得到
$$
[(X,-\iota_X\omega),(Y,-\iota_Y\omega)]_{\rm D}
=\bigl([X,Y],-\iota_{[X,Y]}\omega-\iota_Y\iota_Xd\omega\bigr).
\tag{14.4}
$$
图中和 $[X,Y]$ 配对的一形式只能是 $-\iota_{[X,Y]}\omega$，故封闭等价于 $\iota_Y\iota_Xd\omega=0$ 对所有 $X,Y$ 成立，也就是 $d\omega=0$。

## 14.3 投影固定时，剩下的信息恰是一族叶向二形式

令 $L$ 是极大各向同性子丛，假定切投影的像 $F=\operatorname{pr}_{TM}L$ 有常秩，因而是光滑子丛。记 $F^\circ=\{\alpha:\alpha|_F=0\}$ 为零化子。由配对对称且 $L=L^\perp$，有
$$
L\cap T^*M=F^\circ.
$$
确实，$(0,\alpha)$ 与所有 $L$ 元素配对为零的条件刚好是 $\alpha|_F=0$。给定 $X\in F$，从 $L$ 中取一对 $(X,\alpha)$，则 $-\alpha|_F$ 与选择无关，因为两种选择之差在 $F^\circ$。定义 $\omega_F(X,Y)=-\alpha(Y)$；各向同性使它反对称，投影的局部光滑右逆使它成为光滑的叶向二形式。反过来，由 $F$ 和 $\omega_F$ 唯一恢复
$$
L=\{(X,\alpha): X\in F,\ \alpha|_F=-\iota_X\omega_F\}.
\tag{14.5}
$$
任意光滑子丛 $F$ 和其上的二形式都给出这种极大各向同性子丛：配对抵消，纤维维数是 $\dim F+\dim F^\circ=n$，在局部可用 $F$ 的补丛延拓一形式，故场随点光滑。

**命题 14.2（常秩切投影的判据）。** (14.5) 是 Dirac 结构当且仅当 $F$ 对向量场 Lie 括号封闭，且一旦用 Frobenius 定理把 $F$ 积成叶，$\omega_F$ 限制到每张叶上都是闭二形式。

**证明。** 若 $L$ 是 Dirac 结构，给定切于 $F$ 的 $X,Y$，它们能局部光滑地提起到 $L$，而括号的切分量是 $[X,Y]$，所以 $F$ 封闭。反过来若 $F$ 封闭，在一个叶片上将 (14.2) 的一形式分量限制到切向量，只需用叶片上的 Lie 导数和外微分：这些操作与限制交换，因为相关向量场切于叶。此时 (14.4) 的计算逐叶适用，给出一形式分量的限制
$$
-\iota_{[X,Y]}\omega_F-\iota_Y\iota_X d_F\omega_F,
$$
其中 $d_F$ 沿叶取外微分。该式符合 (14.5) 当且仅当第二项对所有叶向 $X,Y$ 为零，即 $d_F\omega_F=0$。这同时证明必要性和充分性。

由 (14.5)，$L\cap TM$ 就是叶向形式的核。若叶向形式处处无核，余切投影的核为零，而双方丛秩相同，故可反过来写成双向量的图，封闭性给出 Poisson 括号。这也解释了为什么叶向形式即使不能在全空间写成一个闭二形式，仍能定义 Poisson 括号。常秩要求用于把 $F$ 当成光滑子丛；命题 14.1 对 Poisson 图本身却不要求锚的秩恒定。

## 习题

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 从 (14.2) 直接推出括号的对称部分。在实线上取 $a=(\partial_x,0)$ 与 $b=(0,x\,dx)$，分别求 $[a,b]_{\rm D}$ 和 $[b,a]_{\rm D}$，指出为何这不妨碍图上的反对称性。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 在 $\mathbb R^3$ 令 $F=\ker(dz-x\,dy)$、$\omega_F=0$。先证明 $L(F,0)=F\oplus F^\circ$ 是极大各向同性子丛，再找两个截面，证明它不是 Dirac 结构。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 在 $\mathbb R^3$ 令 $F=\ker dz$，叶向形式是 $e^z\,dx\wedge dy$ 在 $F$ 上的限制。求相应的 $\rho$、坐标 Poisson 括号和 $L\cap T^*M$。说明同一个表达式作为环境二形式不闭，为何仍不构成反例。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 对 $\omega=x\,dy\wedge dz$，在 $L_\omega$ 中取切分量为 $\partial_x,\partial_y$ 的两个截面。直接算它们的 Dorfman 括号，找出阻碍封闭的分量，并用 $d\omega$ 再核对一次。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 对 $\pi=z\,\partial_x\wedge\partial_y$，求 $dx,dy,dz$ 的图截面及前两者的 Dorfman 括号。比较 $z\ne0$ 与 $z=0$ 的切投影秩、零化子和图的维数；解释为何“速度突然都为零”不表示余切括号也为零。

</div>

[查看本章题解](SOLUTIONS.md#第十四章)
