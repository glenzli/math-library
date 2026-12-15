# 第四章　投射与内射分解

整数模 $\mathbb Z/m$ 可以用一个生成元和一条关系呈示。若把自由模 $\mathbb Z$ 满射到 $\mathbb Z/m$，其核 $m\mathbb Z$ 仍是自由模，因而两次取自由模就得到一条正合列。一般模的关系还会有关系。逐次取自由满射可持续记录这些关系，关键是两个不同选择所得到的复形能否给出同样的计算。

## 4.1 提升、延拓与足够多对象

**定义 4.1（投射与内射）**　在阿贝尔范畴 $\mathcal A$ 中，对象 $P$ 为投射，若对任意满态射 $q:X\to Y$ 与态射 $a:P\to Y$，存在 $\widetilde a:P\to X$ 使 $q\widetilde a=a$。对象 $I$ 为内射，若任意单态射 $j:A\to B$ 上的态射 $a:A\to I$ 都能延拓为 $\widetilde a:B\to I$。若每个对象都是某个投射对象的满态射像，则称范畴有足够多投射对象。若每个对象都可单射到某个内射对象，则称它有足够多内射对象。

自由 $R$-模为投射，因为可以沿满射逐个提升基向量的像，并由自由泛性质组成同态。每个模都是以其底集为基的自由模的满态射像。在任意阿贝尔范畴中，有限个投射对象的双积仍投射，因为可分别提升在各包含上的限制。投射对象的直和项也是投射，可先沿投影把待提升态射扩到大对象，再沿包含限制所获提升。对偶地，内射对象的有限双积与直和项均内射。投射模还是自由模的直和项，对一个自由满射到该模提升恒等映射即可得到截面。

**命题 4.2**　含幺环 $R$ 的左模范畴有足够多内射对象。

**证明**　先证可除阿贝尔群为内射。设 $D$ 为可除群，给定子群 $A\subseteq B$ 和 $f:A\to D$。对延拓定义域按包含应用 Zorn 引理。若极大延拓的定义域 $S$ 未包含 $b\in B$，考察 $\{n\in\mathbb Z: nb\in S\}$。若它为零，在 $S+\mathbb Z b$ 上可将 $b$ 送到零。若它由正整数 $m$ 生成，选 $d\in D$ 使 $m d=f_S(m b)$，并令 $s+n b$ 取值 $f_S(s)+n d$。两种表示的差来自一个整数倍的关系 $m b\in S$，所以定义良好。两种情形都得到较大延拓，故原延拓定义在 $B$ 上。

$\mathbb Q/\mathbb Z$ 可除。任一阿贝尔群 $M$ 中的非零元素 $x$ 可由某个 $M\to\mathbb Q/\mathbb Z$ 送到非零元素。先在 $\langle x\rangle$ 上取这样的同态，再沿包含延拓。因此将 $M$ 送到以全部这些同态为坐标的直积可得到单射 $M\hookrightarrow I$。内射阿贝尔群的直积仍内射，因为延拓可以逐坐标选取，故 $I$ 内射。

若 $M$ 为左 $R$-模，对 $\operatorname{Hom}_{\mathbb Z}(R,I)$ 规定左作用 $(a\varphi)(r)=\varphi(ra)$。记底群包含为 $j:M\hookrightarrow I$。将 $x$ 送到 $r\mapsto j(rx)$ 得到单射 $R$-模同态，单射性由 $r=1$ 检验。对任何左 $R$-模 $N$，对这个 Hom 模的 $R$-模同态在 $1$ 处取值，与底群同态 $N\to I$ 一一对应。逆构造仍是将 $x$ 送到 $r\mapsto f(rx)$。底群单射上的延拓因而给出 $R$-模单射上的延拓，目标 Hom 模是内射的。证毕。

## 4.2 分解与比较

**定义 4.3（投射与内射分解）**　投射分解是正合增广列

$$
\cdots\longrightarrow P_2\xrightarrow{d_2}P_1\xrightarrow{d_1}P_0
\xrightarrow{\epsilon}M\longrightarrow0
$$

且各 $P_n$ 为投射。单独写 $P_\bullet$ 时，去掉增广并使次数零以下为零。内射分解采用上指标，是正合列 $0\to M\to I^0\to I^1\to\cdots$，且各 $I^n$ 内射。

有足够多投射对象时，先取 $P_0$ 满射到 $M$，再取 $P_1$ 满射到其核，微分为这条满射与核包含的复合。重复此步时，新微分的像是上一微分的核，该步保持正合。依次取余核并嵌入内射对象即得到内射分解。

具体递推中，令 $K_{-1}=M$，依次选 $\epsilon_n:P_n\twoheadrightarrow K_{n-1}$，令 $k_n:K_n\to P_n$ 为其核。对 $n\ge1$ 置 $d_n=k_{n-1}\epsilon_n$。$k_{n-1}$ 为单态射，所以 $\ker d_n=\ker\epsilon_n=K_n$，而 $\operatorname{im} d_{n+1}=K_n$，因为 $\epsilon_{n+1}$ 满射。且 $d_nd_{n+1}=k_{n-1}\epsilon_n k_n\epsilon_{n+1}=0$。当某次 $K_n=0$ 时，后续全取零即可。内射分解的递推是从 $L^{-1}=M$ 开始，取 $j^n:L^{n-1}\hookrightarrow I^n$，置 $q^n:I^n\twoheadrightarrow L^n=\operatorname{coker}j^n$，定义 $d^n=j^{n+1}q^n$。其核为 $\operatorname{im}j^n$。在 $n=0$，这就是增广的像；在 $n>0$，这也是前一步微分的像，因为 $q^{n-1}$ 为满态射。

**定理 4.4（比较定理）**　设 $P_\bullet\to M$ 为投射分解，$Q_\bullet\to N$ 为正合增广列。任意 $f:M\to N$ 都可提升为尊重增广的链映射 $P_\bullet\to Q_\bullet$，任意两个这样的提升链同伦。

**证明**　把增广记作 $d_0^P,d_0^Q$，并令 $v_{-1}=f$。在次数零，沿 $d_0^Q:Q_0\to N$ 提升 $f d_0^P$ 得 $v_0$。设已建到次数 $n-1$。由上一步交换关系，

$$
d^Q_{n-1}v_{n-1}d^P_n=v_{n-2}d^P_{n-1}d^P_n=0.
$$

故待提升的 $v_{n-1}d_n^P$ 经过 $\ker d_{n-1}^Q$。$Q_n$ 满射到此核，$P_n$ 投射，故存在 $v_n:P_n\to Q_n$ 使 $d_n^Qv_n=v_{n-1}d_n^P$。这既建出一个新分量，也维持下一步需要的交换关系。

两个提升之差记为 $u$。$u_0$ 在 $Q$ 的增广下为零，故可选 $h_0:P_0\to Q_1$ 使 $d^Q_1 h_0=u_0$。假设已在较低次数写出同伦等式，在次数 $n>0$ 有

$$
d^Q_n(u_n-h_{n-1}d^P_n)
=u_{n-1}d^P_n-(u_{n-1}-h_{n-2}d^P_{n-1})d^P_n=0.
$$

当 $n=1$ 时取 $h_{-1}=0$。沿 $Q_{n+1}\to\ker d^Q_n$ 提升得到 $h_n$，满足 $d^Q_{n+1}h_n+h_{n-1}d^P_n=u_n$。证毕。

取 $f=1_M$ 可在任意两份投射分解之间双向提升，复合与恒等都是同一个映射的提升，故彼此链同伦。内射版本在对偶范畴中应用定理 4.4。反转箭头把投射的提升条件变成内射的延拓条件，把降次数的增广列变成升次数的内射分解。

## 4.3 将分解放进短正合列

**定理 4.5（Horseshoe 引理）**　给定 $0\to M'\to M\to M''\to0$ 与端项的投射分解 $P'_\bullet\to M'$、$P''_\bullet\to M''$，可取中项的投射分解 $P$ 使 $P_n=P'_n\oplus P''_n$，并使包含、投影组成逐次分裂的短正合复形列。对内射分解有箭头反转的结论。

**证明**　将第零步的对象记作 $K'=M',K=M,K''=M''$。每步从已经得到的短正合列 $0\to K'\xrightarrow{i}K\xrightarrow{p}K''\to0$ 出发，其中 $P'_n\to K'$、$P''_n\to K''$ 是两份给定分解的满射。记为 $\epsilon'$、$\epsilon''$，取 $s:P''_n\to K$ 提升 $\epsilon''$。令中项满射候选为

$$
P'_n\oplus P''_n\longrightarrow K,\qquad (a,b)\longmapsto i\epsilon'(a)+s(b).
$$

将此候选记为 $\epsilon_n$，将两个端项的箭头记为 $\epsilon'_n,\epsilon''_n$。中间方块给出蛇引理的片段

$$
0\to\ker\epsilon'_n\to\ker\epsilon_n\to\ker\epsilon''_n
\to\operatorname{coker}\epsilon'_n
\to\operatorname{coker}\epsilon_n
\to\operatorname{coker}\epsilon''_n\to0.
$$

两端已知为满态射，所以 $\operatorname{coker}\epsilon_n=0$，三个核组成短正合列。取这组核作为下一步的 $K',K,K''$。若 $k_n$ 是中间核的包含，则 $d_n=k_{n-1}\epsilon_n$，故 $\ker d_n=\ker\epsilon_n$ 而 $\operatorname{im}d_{n+1}=\operatorname{im}k_n$。核之间的两个箭头与包含交换，新满射构造也与两个端部箭头交换，因此取它们的复合得到微分时，逐次包含与投影是链映射。

对原短正合列之间的一个态射，也可同时提升到这种分解图。设当前三个待分解对象的比较态射为 $u':K'\to\widetilde K'$、$u:K\to\widetilde K$、$u'':K''\to\widetilde K''$，变量加波浪号表示目标分解。先选两端的提升 $v':P'_n\to\widetilde P'_n$ 和 $v'':P''_n\to\widetilde P''_n$，使 $\widetilde\epsilon'v'=u'\epsilon'$、$\widetilde\epsilon''v''=u''\epsilon''$。再考察

$$
us-\widetilde s v'':P''_n\longrightarrow\widetilde K.
$$

与 $\widetilde p$ 复合后得到 $u''\epsilon''-\widetilde\epsilon''v''=0$，故该差可写成 $\widetilde i w$，其中 $w:P''_n\to\widetilde K'$。沿 $\widetilde\epsilon'$ 提升 $w$ 为 $t:P''_n\to\widetilde P'_n$。所求中项比较是矩阵

$$
v_n=\begin{pmatrix}v'&t\\0&v''\end{pmatrix}.
$$

左分量上，$\widetilde\epsilon_n v_n(a,0)=\widetilde i\,u'\epsilon'(a)=u i\epsilon'(a)$；右分量上，$\widetilde\epsilon_n v_n(0,b)=\widetilde i\,w(b)+\widetilde s\,v''(b)=u s(b)$。所以 $\widetilde\epsilon_n v_n=u\epsilon_n$，且它按指定的 $v',v''$ 与包含、投影交换。取核获得下一步的 $u',u,u''$，从而整组比较是链映射。任意两个这样所得的比较在每个竖直复形上均提升同一个原态射，定理 4.4 逐个给出链同伦。将整条构造在对偶范畴中应用即得内射版本。证毕。

逐次分裂允许将中项微分写为

$$
d_n=\begin{pmatrix}d_n'&\alpha_n\\0&d_n''\end{pmatrix}.
$$

左下角为零是包含为链映射，右下角为 $d_n''$ 是投影为链映射。对 $n\ge2$，从 $d_{n-1}d_n=0$ 的右上角得到 $d'_{n-1}\alpha_n+\alpha_{n-1}d_n''=0$。逐次直和给出了这个矩阵形式；非对角分量 $\alpha_n$ 也进入循环与边界的计算。

## 4.4 一个逐次分裂的具体分解图

考虑 $0\to\mathbb Z/2\to\mathbb Z/4\to\mathbb Z/2\to0$，左箭头送 $[1]$ 到 $[2]$，右箭头约化模二。两端取乘二的两项自由分解。中项取 $\mathbb Z^2\to\mathbb Z/4$ 送 $(x,y)$ 到 $[2x+y]_4$，微分取

$$
d_1=\begin{pmatrix}2&-1\\0&2\end{pmatrix}.
$$

核中的 $(x,y)$ 满足 $y=2b$ 与 $x+b=2a$，故由 $d_1(a,b)$ 给出。矩阵的核为零，因为 $2b=0$ 先推出 $b=0$，再得到 $a=0$。在两个次数上，第一坐标包含和第二坐标投影与乘二交换，增广后也得到原来的左箭头与右箭头。中间映射的非对角项记录了这个短正合列在两个自由分量上的相互作用。

## 练习

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ha-resolution-1">

**练习 4.1**　在 $\mathbb Z$-模范畴中证明 $\mathbb Z/m$ 在 $m\ge2$ 时不是投射对象。用同样的提升条件证明 $R$-模中任何分裂满态射的源若为投射，则其目标为投射。

</div>

<div data-mb-exercise="ha-resolution-2">

**练习 4.2**　计算 $\mathbb Z\xrightarrow{\times6}\mathbb Z\to\mathbb Z/6$ 到 $\mathbb Z\xrightarrow{\times9}\mathbb Z\to\mathbb Z/9$ 的一个提升，使增广处等于 $[x]_6\mapsto[3x]_9$。证明所有提升的差都由一次链同伦给出。

</div>

<div data-mb-exercise="ha-resolution-3">

**练习 4.3**　验证 $0\to\mathbb Z\to\mathbb Q\to\mathbb Q/\mathbb Z\to0$ 是内射分解，并写出计算 $\operatorname{Hom}_{\mathbb Z}(\mathbb Z/m,-)$ 时得到的两项上链复形。

</div>
