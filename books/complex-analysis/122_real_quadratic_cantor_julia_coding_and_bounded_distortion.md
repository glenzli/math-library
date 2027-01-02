# 第一百二十二章 实二次 Cantor Julia 集的符号编码与有界畸变

第121章确定了一致膨胀多项式的 Green 测度维数，其中 $p(z)=z^2-c$、实参数 $c\ge3$ 给出了可直接验证的例子。该族 Julia 集为由两个收缩逆分支生成的实 Cantor 集。本章建立二元符号编码、平衡测度的圆柱质量公式及区间长度的有界畸变估计。这些结果将用于下一章确定整个 Julia 集的 Hausdorff 维数。

## 122.1 复圆盘上的收缩逆分支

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

由圆盘的凸性，沿线段积分可知各分支在 $D$ 上均为 $q$-Lipschitz 映射。在实区间 $I$ 上，两个分支的像分别为 $[a,\beta]$ 和 $[-\beta,-a]$，为彼此分离的子区间。上述收缩估计适用于整个复圆盘，而非仅实轴，用于证明所有填充点均为实点。

## 122.2 填充 Julia 集与二元符号动力共轭

对于有限字 $w=(w_1,\ldots,w_n)\in\{+,-\}^n$，记 $f_w=f_{w_1}\circ\cdots\circ f_{w_n}$，$I_w=f_w(I)$。空字对应恒等映射和 $I$。对任意无限字 $\omega=(\omega_1,\omega_2,\ldots)$，这些闭区间逐层嵌套，且

$$
|I_{\omega_1\cdots\omega_n}|\le2\beta q^n\longrightarrow0.
$$

故其交集恰为一点 $x_\omega\in I$。满足 $p(x_\omega)=x_{\operatorname{shift}\omega}$：对有限层应用 $p\circ f_{\omega_1}=\operatorname{id}_{I}$（限制于实区间 $I$），再取嵌套极限即可。轨道始终位于 $I$，所以 $x_\omega\in K$。

反之，对任意 $z\in K$，其轨道位于 $D$ 中。由 $p^{\circ j}(z)$ 返回 $p^{\circ (j-1)}(z)$ 时，必应用上述两个逆分支之一。因此存在符号序列 $\omega$，使 $z=f_{\omega_1\cdots\omega_n}(p^{\circ n}(z))$。由于 $f_{\omega_1\cdots\omega_n}$ 在 $D$ 上为 $q^n$-Lipschitz 映射，

$$
|z-f_{\omega_1\cdots\omega_n}(0)|\le\beta q^n\longrightarrow0.
$$

用于逼近的各点均位于实轴及相应的嵌套实区间中，故 $z=x_\omega$。综上，

$$
K=\bigcap_{n\ge0}\bigcup_{|w|=n}I_w=\{x_\omega:\omega\in\{+,-\}^{\mathbb N}\}\subset I .
$$

由于平面中的 $K$ 内部为空，故 $J=\partial K=K$。两个不同的无限字在首次分歧的位置落入同一单调逆分支所映出的两个不交区间，故编码映射为单射；上述论证已证明满射。该映射连续（前 $n$ 个符号相同则距离至多 $2\beta q^n$），由符号空间的紧性和目标空间的 Hausdorff 性可知它为同胚。因此 $p|_J$ 与二元单边移位共轭。

具体地，若无限字以前缀 $w$ 开始，则其编码点属 $f_w(J)\subset I_w\cap J$。反之，编码点属于 $I_w\cap J$ 时，因同层圆柱区间两两不交，其前缀必为 $w$，故该点属 $f_w(J)$。于是 $f_w(J)=I_w\cap J$。圆柱在符号空间是开闭集，通过编码同胚在 $J$ 中也为开闭集。这一同胚还说明 $J$ 非空、无孤立点且全不连通，因而确为实 Cantor 集。

## 122.3 Green 测度的圆柱质量

令 $\mu$ 为 Green 平衡测度。由 $p^*\mu=2\mu$，每个单值逆分支的像质量为原集合的一半：对于 Borel 集 $A\subset J$，

$$
\mu(f_+(A))=\mu(f_-(A))=\tfrac12\mu(A).
$$

将相应逆分支像的指标函数代入平衡关系：$A$ 中每个目标点在该像内恰有一个重数为一的原像，其余目标点无此原像。迭代应用此式，并利用圆柱恒等式 $I_w\cap J=f_w(J)$，得

$$
\mu(I_w)=2^{-|w|}.
$$

因此 $\mu$ 在二元编码下恰对应于等概率独立符号的乘积概率，并非按实区间的长度赋权。各圆柱为 $J$ 的相对开闭集，且有限圆柱生成符号空间的 Borel σ 代数，故圆柱质量唯一确定此概率测度。

## 122.4 有界导数畸变及圆柱长度准乘法性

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

令 $C=\exp[2\beta L_0/(1-q)]$，则任意字对应的导数模上确界与下确界之比不超过 $C$。设归一化圆柱长度为 $l_w=|I_w|/(2\beta)$，则其介于 $r_-^{|w|}$ 与 $q^{|w|}$ 之间。由 $f_w$ 的单调性，$|I_w|=\int_I|f_w'(x)|dx$，同理 $|I_{wv}|=\int_{I_v}|f_w'(x)|dx$。利用统一导数比估计，得到

$$
\boxed{
C^{-1}l_w l_v\le l_{wv}\le C l_w l_v.
}
$$

上述不等式称为圆柱长度的准乘法性。它表明，即使逆分支不是相似变换，复合区间的归一化长度与各归一化长度的乘积之比仍具有统一的正上下界。

第一级被删除的间隙为 $(-a,a)$，相对长度为 $g=a/\beta>0$。经任意逆分支复合 $f_w$ 映射后，由有界畸变不等式可知，被删除的子间隙长度至少为父区间长度的 $g/C$ 倍。因此对每个字，

$$
l_{w+}+l_{w-}\le(1-g/C)l_w.
$$

下一章将利用这一长度衰减估计及准乘法性，建立压力零点与 Hausdorff 维数之间的关系。

## 习题

<div data-mb-exercise="ch122-ex01">

当 $c=3$ 时写出 $\beta,a$ 并验证 $q<1$，证明两个逆分支在复圆盘 $D$ 上均收缩。

</div>
<div data-mb-exercise="ch122-ex02">

证明 $z\in K$ 必为某个无限二元符号序列所编码的实点，并说明仅有两个实逆分支在实区间上的收缩性为何不足以排除非实填充点。

</div>
<div data-mb-exercise="ch122-ex03">

证明编码映射为同胚且与单边移位共轭。计算前三个符号依次为 $+,-,+$ 的圆柱的 Green 测度。

</div>
<div data-mb-exercise="ch122-ex04">

从链式法则重新证明复合逆分支的对数导数差上界，说明为什么该界与字长无关。

</div>
<div data-mb-exercise="ch122-ex05">

证明一级间隙的相对长度为 $g=a/\beta$，在任何父区间内部删除的相对长度至少为 $g/C$；由此给出第 $n$ 层所有实区间总长度的指数上界。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十二章)
