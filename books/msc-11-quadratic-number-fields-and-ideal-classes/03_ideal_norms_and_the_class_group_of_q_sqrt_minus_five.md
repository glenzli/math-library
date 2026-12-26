# 第三章　用复平面面积算出一个理想类群

在 $O=\mathbb Z[\sqrt{-5}]$ 中，理想 $(2,1+\sqrt{-5})$ 的商只有两个元素。若这个理想由一个元素 $\alpha$ 生成，$\alpha$ 的域范数绝对值就应当为 $2$。然而 $a^2+5b^2=2$ 没有整数解。这个例子暴露了一个非主理想。接下来要决定，除了这个理想以及主理想，是否还存在本质上不同的理想类。

## 3.1 理想范数怎样与域范数相接

沿用前两章的二次数域 $K$ 和整数环 $O$。定义非零整理想 $I$ 的**理想范数**为 $\mathcal N(I)=[O:I]=|O/I|$。其有限性已在第二章中说明。

**命题 3.1（主理想与积的范数）。** 对 $0\ne\alpha\in O$ 与任意非零整理想 $I,J$，有
$$
 \mathcal N((\alpha))=|N_{K/\mathbb Q}(\alpha)|,\qquad
 \mathcal N(IJ)=\mathcal N(I)\mathcal N(J).
\tag{3.1}
$$

**证明。** 乘以 $\alpha=a+b\sqrt d$ 是 $K$ 的 $\mathbb Q$ 线性映射，在基 $1,\sqrt d$ 上的矩阵为
$$
 \begin{pmatrix} a&db\\ b&a\end{pmatrix},
$$
故行列式为 $N_{K/\mathbb Q}(\alpha)$。改到整基 $1,\omega$ 只作相似变换，行列式不变。该整矩阵的像格是 $\alpha O$，它的指数等于行列式绝对值。这个指数公式也可以从平面面积看出。若 $L'\subset L$ 是有限指数子格，$L/L'$ 的代表平移一份 $L$ 的半开基本平行四边形，拼起来是一份 $L'$ 的基本区域。故基本区域的面积之比等于指数。整矩阵的绝对行列式就是这个面积放大率。这里用整基坐标把 $O$ 视为平面的整数格，不要求 $K$ 本身在这个坐标下位于复平面。

再固定一个非零素理想 $\mathfrak p$。上章证明 $I$ 可逆，所以存在 $a_\nu\in I,\ b_\nu\in I^{-1}$ 使 $\sum_\nu a_\nu b_\nu=1$。其中某一项 $ab\notin\mathfrak p$。选 $c\in O$ 使 $cab\equiv1\pmod{\mathfrak p}$。因为 $I I^{-1}=O$，对任意 $x\in I$ 有 $b x\in O$。由
$$
 x-a(cbx)=x(1-cab)\in\mathfrak p I
$$
可知 $I/\mathfrak pI$ 由 $a$ 的类生成。若 $oa\in\mathfrak p I$（$o\in O$），乘 $b$ 得 $oab\in\mathfrak p$，故 $o\in\mathfrak p$。反过来 $o\in\mathfrak p$ 蕴含 $oa\in\mathfrak p I$。所以 $I/\mathfrak p I\simeq O/\mathfrak p$，并有
$$
 \mathcal N(\mathfrak p I)=[O:I]\,[I:\mathfrak p I]=\mathcal N(I)\mathcal N(\mathfrak p).
$$
将 $J$ 按定理 2.2 分解成素理想，反复使用这个等式便得到 (3.1) 的第二条，空积也满足公式。$\square$

## 3.2 理想类只记录相差的主因子

非零分式理想由乘法组成阿贝尔群，单位是 $O$，逆元的存在见定理 2.2。形如 $\alpha O$（$\alpha\in K^\times$）的主分式理想组成子群。定义**理想类群**
$$
 \operatorname{Cl}(K)=
 \{\text{非零分式理想}\}/\{\text{非零主分式理想}\}.
\tag{3.2}
$$
写 $[I]$ 表示 $I$ 的类。两个类相等，恰当且仅当相应理想只相差乘以某个 $K^\times$ 中的元素。因为可用一个正整数清去分式理想的分母，每个类都可用整理想表示。

当 $K=\mathbb Q(\sqrt{-5})$ 时，$\mathfrak p=(2,1+\sqrt{-5})$ 满足 $\mathfrak p^2=(2)$、$\mathcal N(\mathfrak p)=2$。由 (3.1)，若 $\mathfrak p=(\alpha)$，$\alpha$ 必有范数 $2$。但 $\alpha=a+b\sqrt{-5}$ 的范数为 $a^2+5b^2$，没有整数解。这说明 $[\mathfrak p]$ 的阶恰为二。为了证明没有更多类，需要为每个类找到范数足够小的代表。

## 3.3 一个圆盘给出小范数代表

假定 $d<0$，以 $\sqrt d=i\sqrt{|d|}$ 把 $K$ 嵌入复平面。此时 $O$ 是一个真正的平面格，其半开基本平行四边形由 $1,\omega$ 张成，面积为 $|\operatorname{Im}\omega|=\sqrt{|\Delta_K|}/2$。任一非零整理想 $I$ 是其指数为 $\mathcal N(I)$ 的子格，所以基本区域面积为
$$
 A_I=\frac{\sqrt{|\Delta_K|}}2\,\mathcal N(I).
\tag{3.3}
$$
这正是命题 3.1 证明中使用的格指数公式。

**引理 3.2（圆盘中的非零格点）。** 若平面格 $\Lambda$ 的基本区域面积为 $A$，且 $\pi R^2>4A$，则半径 $R$、中心在零的开圆盘包含一个非零格点。

**证明。** 半径 $R/2$ 的开圆盘面积大于 $A$。用半开基本平行四边形的格点平移铺满平面。将圆盘与各平移块的交分别平移回同一基本块。圆盘有界，而格是离散的，所以只需有限多个块。移回后的各块面积之和仍等于圆盘面积，大于基本块的面积，因而至少有两块在移回后相交。各取对应于同一交点的两个原圆盘点，它们之差是两个不同格点平移量之差，因而是非零格点。两点都在半径 $R/2$ 的开圆盘内，距离小于 $R$，故差属于所求开圆盘。$\square$

**定理 3.3（虚二次数域的小范数代表）。** 设 $d<0$。$\operatorname{Cl}(K)$ 的每一个类都含一个整理想 $J$，使
$$
 \mathcal N(J)\le \frac{2}{\pi}\sqrt{|\Delta_K|}.
\tag{3.4}
$$
因此虚二次数域的理想类群有限。

**证明。** 给一个理想类，取整理想 $I$ 表示它的逆类。设 $C=2\sqrt{|\Delta_K|}/\pi$，取任意 $\epsilon>0$。应用引理 3.2 和 (3.3)，令 $R^2=(C+\epsilon)\mathcal N(I)$，可取 $0\ne\alpha\in I$ 使 $|\alpha|^2<(C+\epsilon)\mathcal N(I)$。置 $J=(\alpha)I^{-1}$，因 $\alpha\in I$ 有 $J\subseteq O$，并且 $[J]=[I]^{-1}$。由 $JI=(\alpha)$ 和 (3.1)，以及共轭与复共轭相同，
$$
 \mathcal N(J)=\frac{|N_{K/\mathbb Q}(\alpha)|}{\mathcal N(I)}
 =\frac{|\alpha|^2}{\mathcal N(I)}<C+\epsilon .
$$
取 $\epsilon$ 使 $C+\epsilon$ 不超过严格大于 $C$ 的第一个整数，便由范数为正整数推出 (3.4)。

对每个正整数 $m$，指数为 $m$ 的整理想含 $mO$，因为阶为 $m$ 的有限阿贝尔群 $O/J$ 被 $m$ 湮灭。因此这类理想对应于有限群 $O/mO$ 的若干子群，仅有限多个。式 (3.4) 只允许有限多个 $m$，所以理想类群有限。$\square$

**推论 3.4。** $\mathbb Q(\sqrt{-5})$ 的理想类群同构于 $\mathbb Z/2\mathbb Z$。

**证明。** 这里 $|\Delta_K|=20$，所以 (3.4) 的常数为 $4\sqrt5/\pi<3$。每个类可取范数为 $1$ 或 $2$ 的整理想。范数为 $1$ 只可能是 $O$。范数为 $2$ 的商环必是 $\mathbb F_2$，所以理想必须是 $2$ 上方的素理想。由定理 2.1，唯一的可能是已算出的 $\mathfrak p=(2,1+\sqrt{-5})$。它的类非平凡且平方为单位。因此恰有这两个类。$\square$

同一个类数结论也可由另一种格点界得到。[Keith Conrad，〈Ideal Classes and the Kronecker Bound〉，§3，定理 3.1](https://kconrad.math.uconn.edu/blurbs/gradnumthy/classgroupKronecker.pdf#page=6)

## 习题

[本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 记 $\theta=\sqrt{-5}$。求 $(1+\theta)$ 的范数并在 $O=\mathbb Z[\theta]$ 中分解成素理想。用取值 $\theta=\pm1$ 区分 $3$ 上方的两个素理想。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 在 $\mathbb Q(\sqrt{-5})$ 中列出全部范数不超过 $3$ 的整理想。若 $\mathfrak p$ 是 $2$ 上方的素理想，再求 $\mathfrak p^3$ 的范数并写成 $(2)\mathfrak p$ 的形式。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 证明 $\mathbb Z[\sqrt{-5}]$ 中 $3$ 上方的两个素理想都属于非平凡理想类。用它们的乘积说明这两个类怎样相乘。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 用定理 3.3 证明 $\mathbb Q(\sqrt{-7})$ 的理想类群平凡。再检验在该整数环中，整基元素 $\omega=(1+\sqrt{-7})/2$ 生成一个范数为 $2$ 的素理想。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 在 $\mathbb Z[\sqrt{-5}]$ 中，证明 $2,3,1+\sqrt{-5},1-\sqrt{-5}$ 都是不可约元，并用 $6$ 的两种分解比较元素分解和理想分解。

</div>
