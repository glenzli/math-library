# 第九十五章　紧空间的绝对邻域退缩与有限多面体

本书在研究球面延拓时看到，一般目标空间的连续映射未必能从闭子空间延拓到整个环境；这里若放宽要求，只延拓到该闭子空间的一个开邻域，可能出现更稳定的结论。绝对邻域退缩性质正是这种局部延拓能力的一种拓扑描述，它对所有可能的闭嵌入提出同一个要求。本章在紧度量空间范畴内精确定义该性质，证明它和邻域延拓性质等价，并通过重心细分的显式退缩证明每个有限多面体都具备这种能力。

## 95.1　绝对邻域退缩与绝对邻域延拓

称非空紧度量空间 $K$ 为紧度量范畴的绝对邻域退缩空间（简称 ANR），若对于每个紧度量空间 $Y$ 及闭嵌入 $i:K\hookrightarrow Y$，存在包含 $i(K)$ 的环境开集 $U$ 与连续映射
$$
r:U\longrightarrow i(K),\qquad r|_{i(K)}=\operatorname{id}_{i(K)}.
$$
此 $r$ 为邻域退缩。若对每个闭嵌入总能令 $U=Y$，则称为绝对退缩（AR）。这里明确限定紧度量范畴：只需讨论紧度量环境，不在定义中预先引入任意非紧空间。

相应地，称 $K$ 有紧度量范畴的邻域延拓性质（ANE），若任给紧度量空间 $Y$、闭子集 $A\subseteq Y$ 和连续映射 $f:A\to K$，存在含 $A$ 的开集 $V\subseteq Y$ 与连续延拓 $\widetilde f:V\to K$。

**定理 95.1（紧度量范畴 ANR 与 ANE 等价）。** 非空紧度量空间 $K$ 为 ANR 当且仅当它有上述邻域延拓性质。

**证明。** 若有 ANE，给定闭嵌入 $i:K\hookrightarrow Y$，取闭子集 $A=i(K)$ 并令 $f=i^{-1}:A\to K$。其邻域延拓与 $i$ 复合，便是所需退缩，故 ANR。

反向设 $K$ 为 ANR。给定 $f:A\to K$。若 $A$ 为空，常值延拓即可。否则在紧度量不交并 $Y\sqcup K$ 中，把每个 $a\in A$ 与 $f(a)\in K$ 识别。实际等价关系包括对角线、$f$ 图像及其反向图像、以及
$$
\{(a,b)\in A\times A:f(a)=f(b)\}.
$$
这些均为闭集：图像紧；最后一项为连续映射 $f\times f$ 对 Hausdorff 对角线的逆像，且 $A$ 闭；其有限并闭。故按引理 88.1，所得粘贴商空间 $Z$ 紧度量。记商映射在两部分上的限制为 $j_Y,j_K$。因为 $K$ 中不同点从未被互相识别，$j_K$ 连续单射，紧源与 Hausdorff 目标使它为闭嵌入。由 ANR，有 $j_K(K)$ 的开邻域 $W$ 及退缩 $r:W\to j_K(K)$。取
$$
V=j_Y^{-1}(W),\qquad
\widetilde f=j_K^{-1}\circ r\circ j_Y|_V .
$$
$V$ 开且包含 $A$，因为 $a\in A$ 时 $j_Y(a)=j_K(f(a))$ 属于退缩子空间，所以 $\widetilde f(a)=f(a)$。各复合连续，从而获得邻域延拓。证毕。

## 95.2　单个环境的退缩如何变成任意环境的退缩

Hilbert 立方体 $H=[0,1]^{\mathbb N}$ 带通常积度量。由第二十五章，每个紧度量空间可嵌入 $H$，其像紧闭。

**命题 95.1（Hilbert 立方体中的判据）。** 若紧度量空间 $K$ 的一个嵌入 $e:K\hookrightarrow H$ 的闭像是 $H$ 中某开邻域的退缩，则 $K$ 是 ANR。

**证明。** 设 $W\subseteq H$ 为开邻域，$r:W\to e(K)$ 为退缩。任给闭嵌入 $i:K\to Y$（$Y$ 紧度量），映射 $e\circ i^{-1}:i(K)\to H$ 的每个实坐标取值于 $[0,1]$。由有界 Tietze 延拓，分别延拓各坐标到全 $Y$，从而给出连续映射 $g:Y\to H$；连续性由积拓扑定义保证。令 $U=g^{-1}(W)$，它开且含 $i(K)$。映射
$$
i\circ e^{-1}\circ r\circ g|_U:U\to i(K)
$$
连续，并且在 $i(K)$ 上为恒等。因此任意闭嵌入都有邻域退缩，得 ANR。证毕。

同样的证明适用于已知某一欧氏空间开邻域退缩的紧子空间，先逐坐标延拓到欧氏空间即可。若嵌入到 $H$ 且整个 $H$ 有退缩（不需要缩小到邻域），同样构造在整个 $Y$ 上定义，因此得到 AR 的充分条件。

## 95.3　有限多面体的显式邻域退缩

令 $K$ 是顶点集合包含于 $\{1,\ldots,N\}$ 的非空有限抽象单纯复形。几何实现可认同为标准单纯形
$$
\Delta=\{(t_1,\ldots,t_N)\in\mathbb R^N:t_i\geq0,\ \sum_it_i=1\}
$$
中支持集属于 $K$ 的点的集合 $|K|$。将整个 $\Delta$ 作重心细分 $\operatorname{sd}\Delta$，其顶点按非空面 $\sigma$ 标记，且在细分中的每个单纯形由严格包含链 $\sigma_0\subsetneq\cdots\subsetneq\sigma_l$ 给出。记全局重心坐标函数为 $\lambda_\sigma(x)$（在各单纯形线性，其他顶点坐标为零）。因此任点的正坐标对应一条包含链。

**定理 95.2（有限多面体为 ANR）。** 非空有限单纯复形几何实现 $|K|$ 为紧度量范畴的 ANR。

**证明。** $\operatorname{sd}K$ 是 $\operatorname{sd}\Delta$ 的子复形，其顶点正是属于 $K$ 的非空面重心。定义
$$
b(x)=\sum_{\sigma\in K,\ \sigma\ne\varnothing}\lambda_\sigma(x),
\qquad U=\{x\in\Delta:b(x)>0\}.
$$
这是 $\Delta$ 中开集且包含 $|K|$，因为在 $|K|$ 上所有正坐标来自 $\operatorname{sd}K$，故 $b=1$。对 $x\in U$，以 $v_\sigma$ 表示面重心，设置
$$
r(x)=\frac{\sum_{\sigma\in K,\ \sigma\ne\varnothing}
\lambda_\sigma(x)v_\sigma}{b(x)}.
\tag{95.1}
$$
正系数对应 $x$ 的原包含链中属于 $K$ 的子链，由 $b(x)>0$ 知该子链非空。因此归一化凸组合落在 $\operatorname{sd}K$ 的一个单纯形中，即落在 $|K|$。式 (95.1) 连续，且在 $|K|$ 上保留全部正坐标，故为邻域退缩。

为获得欧氏环境的开邻域，设
$$
D=\{x\in\mathbb R^N:\sum_i\max(x_i,0)>0\},\qquad
P(x)=\frac{(\max(x_i,0))_{i=1}^N}{\sum_i\max(x_i,0)}.
$$
$D$ 开且包含 $\Delta$，$P:D\to\Delta$ 连续并固定 $\Delta$。因此 $P^{-1}(U)$ 为欧氏开邻域，且 $r\circ P$ 是到 $|K|$ 的退缩。对任何紧度量环境中的闭嵌入，逐坐标 Tietze 延拓其到这一欧氏实现的映射，再取该开邻域的逆像并复合退缩，正如命题 95.1 所论证，得到任意闭嵌入中的退缩。故 $|K|$ 为 ANR。证毕。

公式 (95.1) 的关键不是将邻近坐标粗暴地舍入到某顶点，而是在重心细分的链结构中删去不属于子复形的坐标，再归一化。剩余正坐标仍在同一链子单纯形内，这正是连续退缩良定义的原因。

## 习题

[查看本章题解](SOLUTIONS.md#第九十五章)

<div data-mb-exercise="ch95-ex01" data-mb-answer="ch95-ex01-answer">

**练习 95.1（邻域延拓推出退缩）。** 若紧度量空间 $K$ 有 ANE，且 $i:K\to Y$ 是闭嵌入，明确写出待延拓的映射和得到退缩的复合。

</div>

<div data-mb-exercise="ch95-ex02" data-mb-answer="ch95-ex02-answer">

**练习 95.2（粘贴关系闭性）。** 对闭集 $A\subseteq Y$ 与连续 $f:A\to K$，说明集合 $\{(a,b)\in A^2:f(a)=f(b)\}$ 为闭集，并解释为什么粘贴商中的 $K$ 像仍同胚于 $K$。

</div>

<div data-mb-exercise="ch95-ex03" data-mb-answer="ch95-ex03-answer">

**练习 95.3（单纯形归一化）。** 对欧氏向量 $x=(-1,2,3)$ 计算定理 95.2 中的 $P(x)$，解释它为何落在标准二维单纯形内。

</div>

<div data-mb-exercise="ch95-ex04" data-mb-answer="ch95-ex04-answer">

**练习 95.4（重心链上的退缩）。** 在二维标准单纯形中令 $K$ 为其边界。考虑重心细分链 $\{1\}\subset\{1,2\}\subset\{1,2,3\}$ 上一个点，其三权重为 $(1/5,3/10,1/2)$。用 (95.1) 计算退缩点在链前两顶点上的归一化权重及原标准顶点坐标。

</div>

<div data-mb-exercise="ch95-ex05" data-mb-answer="ch95-ex05-answer">

**练习 95.5（闭立方体是 AR）。** 用逐坐标截断与 Tietze 延拓证明闭立方体 $[0,1]^n$ 为紧度量范畴的 AR。

</div>
