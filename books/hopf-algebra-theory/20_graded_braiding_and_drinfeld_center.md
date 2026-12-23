# 第二十章　交叉时谁来作用：分次张量与 Drinfeld 中心

普通群表示的两个张量因子直接交换，交换两次就还原。但加上共轭标签后，直接交换会把乘积标签 $xy$ 变成 $yx$，一般不同。若第一个因子先用自己的标签作用于另一个因子，再交换，两者的总标签恰会保持。更重要的是，这个非对称交换并不是额外猜出的规则：只要一个群表示能够以相容方式穿过任何另一个群表示，就可以从它穿过正则表示的结果中反推出原来的全部标签。本章明确写出这两个相反方向的构造，再用 $S_3$ 的三维模求一份实际的张量分解。

## 20.1　在张量积里先乘标签

沿用[第十九章](19_finite_group_drinfeld_double_and_centralizers.md)的有限群 $G$ 和 $D_k(G)$。本章的 $\operatorname{Rep}$ 指有限维左模的范畴。从余乘 (19.2) 可知，对两个模 $V,W$，
$$
(V\otimes W)_a=\bigoplus_{xy=a}V_x\otimes W_y,\qquad
g(v\otimes w)=gv\otimes gw .
\tag{20.1}
$$
第一个式子是 $P_a$ 在张量积上的投影公式，第二个式子来自 $U_g$ 是类群元。单位对象是支撑在 $e$ 上的一维平凡表示，这由余单位给出。

**命题 20.1（交叉的显式式子）。** 对齐次向量 $v_x\in V_x$，公式
$$
c_{V,W}(v_x\otimes w)=x\cdot w\otimes v_x
\tag{20.2}
$$
给出自然的可逆交换映射。这些交换既保持 $D_k(G)$ 的作用，又满足编织的两个六边形恒等式。

**证明。** 若 $w\in W_y$，右边的两个标签顺序为 $xyx^{-1},x$，乘积仍为 $xy$，故保分次。对任意 $g$，先作用 $g$ 后交换所得首项为 $(gxg^{-1})\cdot gw=g(x\cdot w)$，所以群等变。逆映射在 $w\otimes v_x$ 上为 $v_x\otimes x^{-1}\cdot w$。自然性来自保持标签和群作用的态射。将张量积的通常结合识别省略，第一条六边形比较将 $v_x$ 直接穿过 $W\otimes U$ 或依次穿过两者，最后都是 $xw\otimes xu\otimes v_x$。第二条比较让 $v_x\otimes w_y$ 直接穿过 $u$，或者让 $w_y$ 先过去、再让 $v_x$ 过去；最后都是 $(xy)u\otimes v_x\otimes w_y$。这给了两个恒等式而不是仅验了交换本身。$\square$

## 20.2　由正则表示恢复标签

对普通表示范畴 $\operatorname{Rep}_k(G)$，其 **Drinfeld 中心** 的一个对象是 $(V,\gamma)$：$V$ 是 $G$-表示，且有一族对其他表示 $W$ 自然的 $G$-等变同构 $\gamma_W:V\otimes W\to W\otimes V$，称为半编织。它在单位上是标准识别，并要求
$$
\gamma_{W\otimes U}
  =(1_W\otimes\gamma_U)(\gamma_W\otimes1_U).
\tag{20.3}
$$
对象间的态射是与这些同构全部相容的 $G$-线性映射。中心的编织将 $(V,\gamma)$ 与 $(W,\eta)$ 交换时取 $\gamma_W$；构造新张量对象的半编织时，先让右因子穿过第三个因子，再让左因子穿过。

**定理 20.2（标签结构等同于中心结构）。** 有编织张量等价
$$
\operatorname{Rep}(D_k(G))\simeq\mathcal Z(\operatorname{Rep}_k(G)).
$$
其到右边的函子忘掉分次但用 (20.2) 提供半编织，逆函子可由 $\gamma_{kG}$ 显式恢复投影 $P_x$。

**证明。** 给分次时，对一个没有分次的 $W$ 仍可用 (20.2)：等变性、自然性、逆公式不依赖 $W$ 的标签。命题 20.1 的第一条六边形计算给 (20.3)。反过来，在左正则表示的基上定义线性算子 $p_x$，使
$$
\gamma_{kG}(v\otimes e)=\sum_{x\in G}x\otimes p_x(v).
$$
任一 $w\in W$ 给出 $G$-线性映射 $f_w:kG\to W,\ g\mapsto gw$，故由自然性
$$
\gamma_W(v\otimes w)=\sum_{x\in G}xw\otimes p_x(v).
\tag{20.4}
$$
取单位表示给 $\sum_xp_x=1_V$。取 $W=U=kG$，将 (20.3) 两边作用在 $v\otimes e\otimes e$：左边由 (20.4) 给 $\sum_x x\otimes x\otimes p_x(v)$，右边给 $\sum_{x,y}x\otimes y\otimes p_y p_x(v)$。逐个比较基系数得到 $p_y p_x=\delta_{x,y}p_x$。再用 $G$-等变性，左边直接交换 $gv\otimes g$ 给 $\sum_x xg\otimes p_x(gv)$，另一边先交换 $v\otimes e$ 后给 $g$ 作用，得 $\sum_y gy\otimes gp_y(v)$。对应 $x=gyg^{-1}$，所以 $p_{gyg^{-1}}g=gp_y$。这正好是第十九章的分次相容条件，给出所需模结构。

两构造在对象上由 (20.4) 互逆，在态射上由与所有 $p_x$ 交换这一条件互逆（必要性在正则表示上比较系数，充分性用 (20.4)）。中心里对张量对象作半编织时，先作用 $y$ 再作用 $x$ 到第三因子，故其标签正为 $xy$，与 (20.1) 同；单位对应 $e$。中心的编织定义又与 (20.2) 同式，故得到编织张量等价。$\square$

这一证明针对有限群的普通表示，不以所有范畴都是某个有限群的表示范畴为前提。关于等变层、共轭类和中心的另一种组织方式，可参看 [Pavel Etingof，Solvable Fusion Categories and a Categorical Burnside’s Theorem，§3.4](https://www.math.uchicago.edu/~drinfeld/langlands/etingof111008.pdf#page=6)。

## 20.3　在 $S_3$ 的对换类上直接拆张量

**例题 20.3（对换模的平方）。** 在 $k=\mathbb C$ 上，令 $T$ 以三个对换为基标签，基向量 $e_t$ 由共轭置换，即 $g e_t=e_{gtg^{-1}}$。这是对换类上的中心化群平凡模所给的三维简单模。$T\otimes T$ 的基由有序对换对 $(s,t)$ 给出，标签是 $st$。

若 $s=t$，积为 $e$，这三个基向量形成 $S_3$ 对三个对换的置换模。它拆成常数方向及坐标和为零的二维子空间；后者简单，因为对任一非零向量，某两坐标不同，减去互换这两坐标的向量就产生一条坐标差，而群作用使这些差张成整个二维空间。于是单位类部分给 $\mathbf1_e\oplus\operatorname{Std}_e$。

若 $s\ne t$，积为某个三循环。固定 $r=(123)$，有三个有序对满足 $st=r$，对每个 $s$ 唯一由 $t=sr$ 决定；其余三个积为 $r^{-1}$。$Z_G(r)=\langle r\rangle$ 循环置换标签为 $r$ 的那三个有序对，所以这一纤维是 $C_3$ 的正则模，含每种一维特征恰一次。用第十九章的矩阵块识别，令 $W_{r,\chi}$ 表示由三循环类、中心化群特征 $\chi$ 所给的二维模，则
$$
T\otimes T\simeq \mathbf1_e\oplus\operatorname{Std}_e
   \oplus\bigoplus_{\chi\in\widehat{C_3}}W_{r,\chi}.
$$
维数 $1+2+3\cdot2=9$。这不是只比较维数：每个支撑上的指定中心化群都已实际算过。

## 习题

[查看本章题解](SOLUTIONS.md#第二十章)

<div data-mb-exercise="ch20-ex01">

**练习 20.1。** 设 $G=C_2=\{e,s\}$、$k=\mathbb C$。取一个一维平凡表示，全部放在标签 $s$ 上。分别求它穿过平凡表示与符号表示的半编织，写出作用在 $v\otimes e\in V\otimes kG$ 时的值，并核对由此恢复的两个投影。

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2。** 设 $G=C_3=\langle r\rangle$、$k=\mathbb C$，$\omega$ 是本原三次单位根。取一维模 $V$ 支撑在 $r$、群作用平凡，取 $W$ 支撑在 $e$、$r$ 在其上乘 $\omega$。求两种交叉及其复合；判断这一编织是否对称。

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3。** 沿用例题 20.3 的 $T$，令 $L$ 是支撑在 $e$ 的 $S_3$ 符号表示。确定 $T\otimes L$ 的共轭类和中心化群特征，判断它是否仍与 $T$ 同构。

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4。** 在 $T\otimes T$ 中固定积标签 $r=(123)$ 的三维空间。证明交换 $c_{T,T}$ 在这三个基向量上作一个三循环，并检查它等于中心化群元素 $r^{-1}$ 的共轭作用。

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5。** 对任何这样的分次模，定义 $\theta_V(v_x)=x v_x$。证明 $\theta_V$ 是自然模自同构，并验证
$$
\theta_{V\otimes W}
  =c_{W,V}c_{V,W}(\theta_V\otimes\theta_W).
$$
提示：第二次交换时第一个标签是 $xyx^{-1}$，不是 $y$。

</div>
