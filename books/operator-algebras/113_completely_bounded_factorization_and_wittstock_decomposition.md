# 第一百一十三章　完全有界映射怎样分解成表示夹乘与完全正之差

完全正映射的 Stinespring 表示用同一个算子在左右压缩一个星表示，因此始终保持正性。一般线性映射可能不保正，甚至不保伴随，但只要所有矩阵放大具有统一范数界，就仍可借上章的算子系统技巧进行类似分解。不同之处在于左右两侧不必是同一个算子。本章将 Arveson 延拓与 Stinespring 膨胀结合，精确得到完全有界范数的夹乘表达式，以及向整个 C* 代数延拓的结论。再将自伴完全有界映射写成两个完全正映射之差，最后用转置映射计算一个具有非平凡完全有界范数的例子。

## 113.1　两个不同压缩算子的分解

本章设 $A$ 是非零含幺 C* 代数，$E\subset A$ 是闭复线性子空间，$u:E\to B(H)$ 是线性映射。

**定理 113.1（完全有界的表示夹乘分解）。** $u$ 完全有界，当且仅当存在 Hilbert 空间 $K$、含幺星表示 $\sigma:A\to B(K)$、有界算子 $V,W:H\to K$ 使

$$
u(a)=V^*\sigma(a)W\qquad(a\in E).
$$

而且

$$
\|u\|_{\rm cb}=\inf\{\|V\|\|W\|:u(a)=V^*\sigma(a)W\},
$$

下确界可取到，可以选 $\|V\|,\|W\|\le\sqrt{\|u\|_{\rm cb}}$。

**证明。** 若这样的分解存在，用 $\sigma^{(n)}$ 和 $V,W$ 的对角放大立即得 $\|u^{(n)}\|\le\|V\|\|W\|$ 对每个 $n$ 成立，故完全有界且这是范数上界。

反向先设 $\|u\|_{\rm cb}\le1$。由定理 112.4，$\Psi_u:\mathcal S(E)\to B(H\oplus H)$ 含幺完全正。用第 46 章 Arveson 延拓，它延拓为 $\Phi:M_2(A)\to B(H\oplus H)$ 含幺完全正；再由 Stinespring 定理，

$$
\Phi(b)=T^*\Pi(b)T,\qquad T:H\oplus H\longrightarrow \mathcal L
$$

为等距算子，$\Pi$ 是含幺星表示。设 $p_i=e_{ii}\otimes1_A$、$q_i=e_{ii}\otimes I_H$。因为 $p_i\in\mathcal S(E)$，$\Phi(p_i)=q_i$，且 $p_i$、$q_i$ 都是投影，乘法域的两条平方等式成立。更直接地，

$$
\|\Pi(p_i)T\xi-Tq_i\xi\|^2
=\|\Pi(p_i)T\xi\|^2-2\operatorname{Re}\langle\Pi(p_i)T\xi,Tq_i\xi\rangle+\|Tq_i\xi\|^2=0,
$$

因为第一项和第三项均为 $\|q_i\xi\|^2$，中间内积也等于同一值（用 $T^*\Pi(p_i)T=q_i$）。所以 $\Pi(p_i)T=Tq_i$。

令 $K=\Pi(p_1)\mathcal L$，$\sigma(a)=\Pi(e_{11}\otimes a)|_K$。$\Pi(e_{21}\otimes1_A)$ 是从 $K$ 到 $\Pi(p_2)\mathcal L$ 的酉识别，因为矩阵单位的初末投影分别是这两者。映射

$$
J:K\oplus K\to\mathcal L,\qquad J(\xi,\eta)=\xi+\Pi(e_{21}\otimes1_A)\eta
$$

因此为幺正，且矩阵单位运算给

$$
J^*\Pi([a_{ij}])J=[\sigma(a_{ij})].
$$

上一段的投影交织关系使 $J^*T$ 为块对角算子 $\operatorname{diag}(V_0,W_0)$，其中 $V_0,W_0:H\to K$ 都为等距（因为 $T$ 等距）。对 $a\in E$，$\Phi(e_{12}\otimes a)=e_{12}\otimes u(a)$，取 Stinespring 表示的右上块，得 $u(a)=V_0^*\sigma(a)W_0$。

现在若 $C=\|u\|_{\rm cb}>0$，将上述构造用于 $u/C$，再令 $V=\sqrt C V_0,W=\sqrt C W_0$，便得到所需分解与 $\|V\|\|W\|\le C$。若 $C=0$，$u=0$，取任意含幺表示并设 $V=W=0$。第一段的上界证明 $C$ 不超过任何分解的范数乘积，因此所得分解达到下确界。证毕。

这里 $\Psi_u$ 的含幺性至关重要：它使 Stinespring 算子等距，系统中预先规定的两个对角投影使表示按相同的二块结构分裂。原映射本身的单位值完全不需要定义。

## 113.2　不增范数的延拓

**推论 113.2（Wittstock 延拓）。** 任意完全有界 $u:E\to B(H)$ 可延拓为 $\widetilde u:A\to B(H)$，且 $\|\widetilde u\|_{\rm cb}=\|u\|_{\rm cb}$。

**证明。** 选定理 113.1 的最优分解，在整个 $A$ 上定义 $\widetilde u(a)=V^*\sigma(a)W$。同一放大夹乘估计给 $\|\widetilde u\|_{\rm cb}\le\|V\|\|W\|\le\|u\|_{\rm cb}$。反向不等式来自限制到 $E$，因为 $M_n(E)$ 的范数由 $M_n(A)$ 继承。证毕。

该延拓一般不唯一，不要求 $\widetilde u$ 保正；完全正映射另有 Arveson 延拓。值域这里是 $B(H)$，并未声称可延拓到任意给定的 C* 子代数内部。

## 113.3　自伴映射的完全正差分解

令 $u:A\to B(H)$ 完全有界，并称 $u$ 自伴，若 $u(a^*)=u(a)^*$ 对所有 $a\in A$ 成立；这不等同于 Hilbert 空间算子的自伴。

**定理 113.3（Wittstock 自伴分解）。** 若 $u$ 既完全有界又自伴，则存在完全正 $u_+,u_-:A\to B(H)$，使

$$
u=u_+-u_-,\qquad
\|u_++u_-\|=\|u\|_{\rm cb}.
$$

**证明。** 记 $C=\|u\|_{\rm cb}$，由定理 113.1 选 $u(a)=V^*\sigma(a)W$，$\|V\|,\|W\|\le\sqrt C$。自伴性意味着同时有

$$
u(a)=u(a^*)^*=W^*\sigma(a)V.
$$

令

$$
u_\pm(a)=\tfrac14(V\pm W)^*\sigma(a)(V\pm W).
$$

它们由 Stinespring 形式完全正，且展开给 $u_+(a)-u_-(a)=\tfrac12(V^*\sigma(a)W+W^*\sigma(a)V)=u(a)$。两者之和也是完全正，由单位处的范数公式

$$
\|u_++u_-\|=\tfrac12\|V^*V+W^*W\|\le C.
$$

为证明等号，不能只用两个映射的范数之和上界。将差表示为

$$
u(a)=
\begin{bmatrix}(V+W)/2\\ (V-W)/2\end{bmatrix}^{\!*}
\begin{pmatrix}\sigma(a)&0\\0&\sigma(a)\end{pmatrix}
\begin{bmatrix}(V+W)/2\\ -(V-W)/2\end{bmatrix}.
$$

两侧柱算子的范数平方均等于 $\|(V^*V+W^*W)/2\|$，故由任意表示夹乘的完全有界估计，$C\le\|(V^*V+W^*W)/2\|=\|u_++u_-\|$。于是等号成立。证毕。

对一般完全有界复线性 $u:A\to B(H)$，令 $u^\sharp(a)=u(a^*)^*$，则在矩阵级 $(u^\sharp)^{(n)}(X)=(u^{(n)}(X^*))^*$，故其完全有界范数相同。$u_1=(u+u^\sharp)/2$ 与 $u_2=(u-u^\sharp)/(2i)$ 均自伴且完全有界，$u=u_1+iu_2$。分别用定理 113.3 分解，得一般 $u$ 可写成四个完全正映射按系数 $1,-1,i,-i$ 的线性组合。此处不声称这些完全正部分具有某种唯一选法。

## 113.4　有限矩阵转置的完全有界范数

转置映射 $\tau:M_d(\mathbb C)\to M_d(\mathbb C)$，$\tau(a)=a^{\mathsf T}$，为普通等距且保星。但当 $d>1$ 时它并非完全正。

**命题 113.4（转置的完全有界范数）。** $\|\tau\|_{\rm cb}=d$。

**证明。** 先用矩阵单位计算

$$
\tau(a)=\sum_{i,j=1}^d E_{ij}aE_{ij}.
$$

写 $\sigma(a)=\operatorname{diag}(a,\ldots,a)$ 作用在 $d^2$ 个副本上。定义 $V,W:\mathbb C^d\to(\mathbb C^d)^{d^2}$，各分量分别为 $(E_{ji}\xi)_{i,j}$ 和 $(E_{ij}\xi)_{i,j}$，则 $\tau(a)=V^*\sigma(a)W$。且

$$
V^*V=\sum_{i,j}E_{ij}E_{ji}=dI,\qquad
W^*W=\sum_{i,j}E_{ji}E_{ij}=dI.
$$

故 $\|\tau\|_{\rm cb}\le d$。反向，取 $M_d(M_d)$ 中的翻转算子

$$
F=\sum_{i,j}E_{ij}\otimes E_{ji}.
$$

它在 $\mathbb C^d\otimes\mathbb C^d$ 上交换两个张量因子，为幺正自伴算子，范数一。应用 $\operatorname{id}\otimes\tau$ 得 $\sum_{i,j}E_{ij}\otimes E_{ij}=|\zeta\rangle\langle\zeta|$，其中 $\zeta=\sum_i e_i\otimes e_i$。该秩一算子的范数为 $\|\zeta\|^2=d$，因此第 $d$ 阶放大已达到下界。证毕。

若 $d=1$，转置就是恒等映射，结论为一；若 $d>1$，完全正映射需要普通范数等于完全有界范数，而转置的两者不同，所以它不是完全正。作为更直接的正性反例，$\operatorname{id}\otimes\tau$ 将正的 $|\zeta\rangle\langle\zeta|$ 送到在反对称张量上具有负特征值的翻转。

## 习题

[查看本章题解](SOLUTIONS.md#第一百一十三章)

<div data-mb-exercise="ch113-ex01">

**练习 113.1（有限和的夹乘界）。** 对同一 Hilbert 空间上有限组 $A_i,B_i$，证明 $u(a)=\sum_iA_i aB_i$ 的完全有界范数不超过 $\|\sum_iA_iA_i^*\|^{1/2}\|\sum_iB_i^*B_i\|^{1/2}$。

</div>

<div data-mb-exercise="ch113-ex02">

**练习 113.2（矩阵角中的非正完全收缩）。** 令 $u:\operatorname{span}\{E_{12}\}\to\mathbb C$，$u(E_{12})=1$。构造 $u$ 到 $M_2(\mathbb C)$ 的完全收缩延拓，给出合适的 $\sigma,V,W$，并说明该延拓不保正。

</div>

<div data-mb-exercise="ch113-ex03">

**练习 113.3（自伴而非正的差分解）。** 令 $D=\operatorname{diag}(1,-1)$，$u(a)=(Da+aD)/2$ 于 $M_2(\mathbb C)$。计算 $\|u\|_{\rm cb}$，并明确写出满足定理 113.3 的两个完全正映射。

</div>

<div data-mb-exercise="ch113-ex04">

**练习 113.4（若要求延拓值落入指定角）。** 取 $A=\mathbb C^3$，$E=\{(a,a,b):a,b\in\mathbb C\}$，$u:E\to E$ 为恒等映射，讨论完全收缩延拓 $A\to A$ 的不唯一性，构造两个值均在 $E$ 的延拓。这个例子说明延拓定理不含唯一性；不要求它证明任意指定子代数皆可作为值域。

</div>

<div data-mb-exercise="ch113-ex05">

**练习 113.5（两阶转置正性失败）。** 对 $d=2$，写出翻转 $F$ 在标准四维张量基下的矩阵和一个负本征向量；由此证明 $\tau^{(2)}$ 不保正，并计算 $\|\tau^{(2)}\|$。

</div>
