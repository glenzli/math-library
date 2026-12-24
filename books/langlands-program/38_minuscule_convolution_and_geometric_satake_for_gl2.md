# 第三十八章　两次微小修改卷起来，为什么多一份行列式表示

一次长度一的格修改只选一条线。连做两次，再把中间格忘掉，通常仍能从最后的格找回中间位置；唯独到上一章的锥顶时，中间格可沿一整条射影直线变化。这条额外纤维在卷积中不只是多出一批几何点，还恰好产生一个支持在锥顶的层。用这个例子，可以直接看见几何 Satake 如何把卷积的两个贡献对应到标准表示张量平方的两项分解。

## 38.1　中间格的记忆把锥顶打开

记 $\mathcal Y$ 为两步格链
$$
 L_0\supset L_1\supset L_2,\qquad
 \dim_\mathbb C(L_0/L_1)=\dim_\mathbb C(L_1/L_2)=1 .
$$
每次商由 $t$ 杀掉且 $L_2$ 含 $t^2L_0$，故这是有限维窗口内的射影旗概形条件。忘掉中间格得 $\pi:\mathcal Y\to Q_2$。先选 $L_1$ 等于选 $\ell=L_1/tL_0\subset V$。以 $S=\mathcal O_{\mathbf P^1}(-1)$ 记这条重言子线，$U=V/S$。利用固定的常数项分解 $L_0=V[[t]]$，有
$$
 L_1/tL_1\simeq \ell\oplus t(V/\ell),\qquad
 \mathcal Y\simeq\mathbf P_{\rm lin}(S\oplus U)
               \simeq\mathbf P_{\rm lin}(\mathcal O\oplus\mathcal O(2)).
\tag{38.1}
$$
第一式是在 $L_1=\ell+tV[[t]]$ 中模掉 $t\ell+t^2V[[t]]$；第二式是继续选 $L_2/tL_1$ 的子线。这个识别在基 $\ell$ 变化时相容，所以 $\mathcal Y$ 是光滑射影曲面，即 Hirzebruch 曲面 $\mathbb F_2$。

**命题 38.1（中间格与例外自交）。** $\pi$ 在 $Q_2\setminus\{o\}$ 上是同构，在锥顶上方的纤维为一条自交数 $-2$ 的截面。

**证明。** 非锥顶，$L_0/L_2\simeq\mathcal O/t^2$，唯一的一维 $\mathcal O$-子模是它的 $t$ 倍，所以 $L_1=L_2+tL_0$。在有限窗口上这个和的维数恒定（是 $W+tV$），因此它也提供代数的逆映射，而不仅是闭点上的唯一性。到锥顶时 $L_2=tL_0$，每个长度一格 $L_1$ 都适用，即得到基上的一条截面。在 (38.1) 中它选出的子线是 $U$：$L_2/tL_1=tV/t\ell$。射影空间中一条子线的切空间是从此子线到商的 $\operatorname{Hom}$；对截面取横向这给法线丛 $\operatorname{Hom}(U,S)=\mathcal O(-2)$。故曲面中的自交数为该线丛的次数 $-2$。$\square$

## 38.2　为什么锥顶纤维给出第二份层

以下取有理系数。记 $IC_{Q_2}$ 为交叉上同调复形，约定在光滑开层限制到常值层 $\mathbb Q[2]$；记 $\mathbb Q_o$ 为支持在锥顶的点层。为了区分已证几何与所用大定理，这里只调用[半小分解定理](https://irma.math.unistra.fr/~lfu/Activities/supporting%20files/Migliorini%20Decataldo_Decomposition%20theorem_Migliorini_Cataldo.pdf)的以下情形：从光滑 $d$ 维簇出发的射影半小映射，将常值复形平移 $d$ 后，其导出推前分解为相关分层的交叉上同调复形；局部系统由纤维最高维的不可约分量给出。所谓半小，是每层上 $2\dim\pi^{-1}(y)$ 不超过层的余维；两者相等的层才相关。

对 (38.1)，开层的余维和纤维维数都是零，锥顶余维二而纤维维数一，故两个层都相关，满足半小条件。局部在锥顶是齐次锥，开层与锥顶给出适用的两层分层；开层上 $\pi$ 是同构，锥顶层只有一点。开层的局部系统是常值秩一，锥顶纤维只有一个不可约分量，其局部交叉形式在代数配对约定下为 $[-2]$，在 $\mathbb Q$ 上非退化。由外引定理得
$$
 R\pi_*\mathbb Q_{\mathcal Y}[2]\simeq IC_{Q_2}\oplus\mathbb Q_o.
\tag{38.2}
$$
因此不能只把「开层上的同构」延到闭包，而把额外的点层丢掉。

例如，由射影丛公式，$\mathcal Y$ 的有理 Betti 数在次数 $0,2,4$ 分别为 $1,2,1$，其余为零。若以 $IH^j(Q_2)=\mathbb H^{j-2}(Q_2,IC_{Q_2})$ 约定交叉上同调次数，则 (38.2) 中的点层只给普通次数二一个 $\mathbb Q$，所以 $IH^j(Q_2)$ 在 $0,2,4$ 各为一维，其余为零。这里用的是有理分解，没有推广到所有系数。

## 38.3　把相同的两个标签读作张量平方

在这个例子中，两个长度一轨道都光滑，其交叉上同调复形是 $\mathbb Q_{\mathbf P^1}[1]$。它们的几何卷积先在有中间格的空间 $\mathcal Y$ 上取经两个修改条件拼合的外积，再按 $\pi$ 作导出推前。由于在各个基底局部图上，两次选择都是射影直线且层都是常值，拼合后的复形就是 $\mathbb Q_{\mathcal Y}[2]$。因此 (38.2) 左边正给两个微小对象的卷积。

接着调用 [Mirković–Vilonen 的几何 Satake 定理](https://arxiv.org/abs/math/0401222)：球形等变反常层的卷积范畴对应到对偶群的表示张量范畴，Schubert 交叉上同调复形对应同标签的不可约最高权表示。这里可将有理系数扩到复系数再使用此对应；$GL_2$ 的对偶群仍为 $GL_2$。若 $V_{\rm dual}$ 表示对偶群的二维标准表示（下标区分对偶群的表示，不表示取线性对偶），则
$$
 (1,0)\ \longleftrightarrow\ V_{\rm dual},\qquad
 (2,0)\ \longleftrightarrow\ \operatorname{Sym}^2 V_{\rm dual},
 \qquad (1,1)\ \longleftrightarrow\ \bigwedge^2 V_{\rm dual}.
$$
独立在线性代数中，以交换两个因子的算子取 $\pm1$ 特征空间，就有 $V_{\rm dual}\otimes V_{\rm dual}=\operatorname{Sym}^2 V_{\rm dual}\oplus\bigwedge^2 V_{\rm dual}$。几何侧的锥顶点层恰对应一维行列式表示。这里实算了两步微小卷积的几何和纤维贡献，只在最后一步使用一般等价；并没有把这个局部例子当作全局几何 Langlands 对应的证明。

## 习题

[查看本章题解](SOLUTIONS.md#第三十八章)

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 对 $L_2=t^2\mathcal Oe_1\oplus\mathcal Oe_2$ 求唯一的中间格。再对 $L_2=tL_0$ 列出所有中间格，说明它们如何构成射影直线。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 在 $\mathcal Y=\mathbf P_{\rm lin}(\mathcal O(-1)\oplus\mathcal O(1))$ 记基底超平面类为 $h$、重言子线的对偶第一 Chern 类为 $\xi$。写出例外截面的除子类，用交叉乘法重新算自交。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 说明 $\pi$ 为什么半小却不小。用 (38.2) 求 $Q_2$ 的交叉上同调 Poincaré 多项式，并指出附加点层在哪一个通常次数贡献维数。

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 在对偶 $GL_2$ 的对角环面上用 $u,v$ 记两个标准权，计算两种张量分量的特征标，并核对几何侧总超上同调维数。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 由上一章锥顶图的 $\mathbb C^2/\{\pm1\}$ 描述，比较其拓扑链环 $S^3/\{\pm1\}$ 在有理系数和 $\mathbb F_2$ 系数下的同调。说明为什么不能从本章的有理分解自动得出同样的模二结论。

</div>
