# 第一百二十二章 实逃逸二次多项式的 Cantor Julia 编码与有界畸变

第121章求出一致膨胀多项式的 Green 测度维数，其中 $p(z)=z^2-c$、实参数 $c\ge3$ 是直接可验证的例子。该族的 Julia 集还具有更具体的结构：它由两个收缩逆分支反复迭代而形成的实 Cantor 集。本章证明这一点，给出精确的二元编码及均匀分枝质量，并证明区间长度的有界畸变。这让下一章能够计算整个 Julia 集的 Hausdorff 维数，而不是仅仅计算某个测度的局部维数。

## 122.1 在复圆盘中构造两个收缩逆分支

固定 $c\ge3$，令 $p(z)=z^2-c$，并定义

$$
\beta=\frac{1+\sqrt{1+4c}}2,\qquad
a=\sqrt{c-\beta},\qquad I=[-\beta,\beta].
$$

有 $\beta^2=c+\beta$，而 $a>1/2$（第121章已验证）。又 $c>\beta$。记 $D=\{z:|z|\le\beta\}$；由第121章的逃逸半径证明，填充 Julia 集 $K$ 包含于 $D$，并满足完全不变性 $p^{-1}(K)=K=p(K)$。

若 $w\in D$，则 $\operatorname{Re}(c+w)>0$，故可取右半平面的解析平方根，定义在 $D$ 的开邻域上的两个逆分支

$$
f_+(w)=\sqrt{c+w},\qquad f_-(w)=-\sqrt{c+w}.
$$

二者映射 $D$ 入自身，因为 $|f_\pm(w)|\le\sqrt{c+\beta}=\beta$。且在 $D$ 上

$$
|f_\pm'(w)|=\frac1{2|\sqrt{c+w}|}\le\frac1{2\sqrt{c-\beta}}=:q<1.
$$

圆盘凸性保证每个分支在 $D$ 上是 $q$-Lipschitz（沿线段积分）。在实区间 $I$ 上，两个分支分别映为 $[a,\beta]$ 和 $[-\beta,-a]$；它们是严格分开的两个子区间。这里收缩不仅在实轴上成立，而是在整个复圆盘上成立，这对排除非实填充点是关键。

## 122.2 填充集与二元符号编码

对于有限字 $w=(w_1,\ldots,w_n)\in\{+,-\}^n$，记 $f_w=f_{w_1}\circ\cdots\circ f_{w_n}$，$I_w=f_w(I)$。空字对应恒等映射和 $I$。对任意无限字 $\omega=(\omega_1,\omega_2,\ldots)$，这些闭区间逐层嵌套，且

$$
|I_{\omega_1\cdots\omega_n}|\le2\beta q^n\longrightarrow0.
$$

故其交集恰为一点 $x_\omega\in I$。满足 $p(x_\omega)=x_{\operatorname{shift}\omega}$：对有限层应用 $p\circ f_{\omega_1}=I$，再取嵌套极限即可。轨道始终位于 $I$，所以 $x_\omega\in K$。

反之，任意 $z\in K$ 的轨道在 $D$ 中。每次从 $p^{\circ j}(z)$ 回到 $p^{\circ (j-1)}(z)$，必为上述两个逆分支之一，因此存在一个符号序列 $\omega$ 使 $z=f_{\omega_1\cdots\omega_n}(p^{\circ n}(z))$。由于 $f_{\omega_1\cdots\omega_n}$ 在 $D$ 上为 $q^n$-Lipschitz，

$$
|z-f_{\omega_1\cdots\omega_n}(0)|\le\beta q^n\longrightarrow0.
$$

右侧近似点全在实轴且属于相应嵌套实区间，故 $z=x_\omega$。综上

$$
K=\bigcap_{n\ge0}\bigcup_{|w|=n}I_w=\{x_\omega:\omega\in\{+,-\}^{\mathbb N}\}\subset I .
$$

因 $K$ 作为平面集合没有内部，$J=\partial K=K$。不同无限字第一次分歧时落在由同一单调逆分支映出的两个不交区间中，故编码单射；上述证明亦给满射。编码连续（前 $n$ 个符号相同则距离至多 $2\beta q^n$），由符号空间紧性和目标 Hausdorff 性得到同胚。因而 $p|_J$ 与二元单边移位共轭。

## 122.3 Green 测度的圆柱质量

令 $\mu$ 为 Green 平衡测度。由 $p^*\mu=2\mu$，每个单值逆分支的像质量为原集合的一半：对于 Borel 集 $A\subset J$，

$$
\mu(f_+(A))=\mu(f_-(A))=\tfrac12\mu(A).
$$

确切地说，$A$ 的任一点在相应逆分支像中恰有一个无重数原像，其余点没有在其中的原像，代入平衡关系即可。反复迭代并利用紧集与圆柱恒等式 $I_w\cap J=f_w(J)$，得到

$$
\mu(I_w)=2^{-|w|}.
$$

这说明 $\mu$ 在二元编码下正是等概率独立符号的乘积概率，而不是按不同实区间长度均匀分配的概率。每个圆柱集合同时开闭于 $J$，且有限圆柱划分生成符号空间 Borel 集，所以圆柱质量确实唯一确定此概率。

## 122.4 统一导数畸变及区间长度乘法

对实区间 $I$ 上的两个逆分支，有

$$
r_-=\frac1{2\beta}\le|f_\pm'(x)|\le q=\frac1{2a}<1,\qquad
\frac d{dx}\log|f_\pm'(x)|=-\frac1{2(c+x)}.
$$

故对数导数有统一 Lipschitz 常数 $L_0=1/[2(c-\beta)]$。对任意字 $w$ 长度 $n$，由链式法则，对任意 $x,y\in I$，

$$
\begin{aligned}
\left|\log|f_w'(x)|-\log|f_w'(y)|\right|
&\le L_0\sum_{j=1}^n
|f_{w_{j+1}\cdots w_n}(x)-f_{w_{j+1}\cdots w_n}(y)|\\
&\le L_0|x-y|\sum_{k=0}^{n-1}q^k
\le\frac{2\beta L_0}{1-q}.
\end{aligned}
$$

定义 $C=\exp[2\beta L_0/(1-q)]$，便有任意字的导数模上确界除以其下确界不超过 $C$。设归一化圆柱长度 $l_w=|I_w|/(2\beta)$，它介于 $r_-^{|w|}$ 与 $q^{|w|}$ 之间。由于 $f_w$ 单调，$|I_w|=\int_I|f_w'(x)|dx$。同理 $|I_{wv}|=\int_{I_v}|f_w'(x)|dx$。统一导数比直接给

$$
\boxed{
C^{-1}l_w l_v\le l_{wv}\le C l_w l_v.
}
$$

这就是长度的准乘法性：虽然每个逆分支不是严格的相似变换，复合长度与长度乘积仍在统一常数范围内。

另外第一级删除的间隙为 $(-a,a)$，相对长度 $g=a/\beta>0$。经任意 $f_w$ 映射后，由畸变界已知子层中至少删除父区间长度的 $g/C$ 倍。因此对每个字，

$$
l_{w+}+l_{w-}\le(1-g/C)l_w.
$$

下一章将用这条长度减缩以及准乘法性建立精确的压力零点维数公式。

## 习题

<div data-mb-exercise="ch122-ex01">

当 $c=3$ 时写出 $\beta,a$ 并验证 $q<1$，证明两个逆分支在复圆盘 $D$ 上均收缩。

</div>
<div data-mb-exercise="ch122-ex02">

严格证明 $z\in K$ 必是由某无限二元符号串编码出的实点，说明仅证明两个实逆分支在实区间收缩是否足以排除非实点。

</div>
<div data-mb-exercise="ch122-ex03">

证明编码为同胚并与单边移位共轭。在此编码下，连续三个符号为 $+,-,+$ 的 Green 测度概率是多少？

</div>
<div data-mb-exercise="ch122-ex04">

从链式法则重新证明复合逆分支的对数导数差上界，说明为什么该界与字长无关。

</div>
<div data-mb-exercise="ch122-ex05">

证明一级间隙的相对长度为 $g=a/\beta$，在任何父区间内部删除的相对长度至少为 $g/C$；由此给出第 $n$ 层所有实区间总长度的指数上界。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十二章)
