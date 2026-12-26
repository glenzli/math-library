# 第二百零五章　边界 KMS 弱闭代数的超有限中心化子与 III 型障碍

规范固定 AF 核在算子范数闭包中已经具有唯一归一化迹。上一章计算边界 KMS 态在 GNS 表示中的模算子后，这个有限投影结构便能够进一步联系到原弱闭代数的中心化子。本章先用周期作用的 Fourier 平均和强星逼近识别模固定代数，并直接证明它恰等于状态的中心化子。随后由 AF 核唯一迹排除中心化子的非平凡中央投影，得到一个超有限 II$_1$ 因子。最后将这一事实与模动态的非平凡性结合，证明整体弱闭代数是 III 型因子，而不是仅仅由单个模算子的离散谱推测其类型。

## 205.1　模固定点的强闭包描述

沿用第 204 章 $(M,H,\Omega)$ 及忠实正规状态 $\widetilde\phi$，并省略 $B$ 的忠实嵌入 $\pi$。记 $\mathcal F=B^\gamma$ 为第 202 章的规范 AF 核。由 (204.5)，模群在 $B$ 上是 $\alpha_{-t\log q}$，其中 $\alpha$ 是原周期规范作用。规范酉群 $U_t$ 在 $H$ 上实施 $\alpha_t$，所以 $\overline\alpha_t=\operatorname{Ad}U_t$ 保持 $M=B''$，并给出其上的强连续（在有界算子轨道的强星拓扑意义下）周期自同构群。它也保持参考向量态，因为 $U_t\Omega=\Omega$。模群与 $\overline\alpha_{-t\log q}$ 在 $M$ 上相同（两者正规且在弱稠密 $B$ 上一致）。

记
$$
N=M^{\sigma^{\widetilde\phi}}=M^{\overline\alpha}
=\{x\in M:\overline\alpha_t(x)=x\text{ 对所有 }t\}.
$$

**定理 205.1（模固定代数的 AF 强闭包）。** 有
$$
N=\mathcal F''\subseteq M .
\tag{205.1}
$$

**证明。** 固定代数为弱闭星子代数；因 $\mathcal F$ 由原规范作用固定，故 $\mathcal F''\subseteq N$。反向取 $x\in N$。由 Kaplansky 密度定理取有界网 $b_i\in B$，使 $b_i\to x$ 强星收敛。令
$$
E_0(b_i)=\frac1{2\pi}\int_0^{2\pi}\alpha_t(b_i)\,dt\in\mathcal F .
$$
该积分对 $B$ 中元素为范数积分。对任意固定 $\eta\in H$，
$$
(\alpha_t(b_i)-\overline\alpha_t(x))\eta
=U_t(b_i-x)U_t^*\eta .
$$
因为 $t\mapsto U_t^*\eta$ 连续，$[0,2\pi]$ 紧，向量轨道集合在 $H$ 中范数紧；且 $b_i-x$ 范数统一有界、逐固定向量强收敛零，使用轨道集合的有限误差网得
$$
\sup_{t\in[0,2\pi]}\|(\alpha_t(b_i)-x)\eta\|\to0 .
$$
因此 $E_0(b_i)\to x$ 强收敛；对伴随同样成立。由 $\mathcal F''$ 强闭，$x\in\mathcal F''$，得到等式。证毕。

这里使用紧向量轨道的统一收敛来处理一般有界网，避免未经论证地将序列版本的控制收敛直接应用于任意网的积分。

## 205.2　中心化子与模固定点的直接识别

状态 $\widetilde\phi$ 的中心化子定义为
$$
M_{\widetilde\phi}=\{x\in M:\widetilde\phi(xy)=\widetilde\phi(yx)\ \text{对任意 }y\in M\}.
$$
在一般模理论中它与模固定代数相同。本章利用规范分次直接证明这一等式。

**引理 205.2（弱闭代数的齐次分量与范数恒等式）。** 对任意整数 $k$，记 $M_k=\{x\in M:\overline\alpha_t(x)=e^{ikt}x\}$。则对 $x\in M_k$，
$$
\widetilde\phi(xx^*)=q^{-k}\widetilde\phi(x^*x).
\tag{205.2}
$$

**证明。** 对任意 $y\in M$ 定义其第 $k$ 个 Fourier 分量
$$
E_k(y)=\frac1{2\pi}\int_0^{2\pi}e^{-ikt}\overline\alpha_t(y)\,dt,
$$
这里可按向量矩阵系数定义弱算子积分；算子轨道有界且强连续，故积分也是通过向量积分定义的有界算子并属于弱闭代数。直接换积分变量得 $E_k(y)\in M_k$，若 $y\in M_k$ 则 $E_k(y)=y$。取有界网 $b_i\in B$ 强星逼近 $x$。与定理 205.1 相同的紧轨道有限网论证，乘上有模长一的标量因子，不改变统一误差，故 $E_k(b_i)\to E_k(x)=x$ 强星收敛。每个 $E_k(b_i)\in B_k$，所以 (204.2) 给
$$
\phi(E_k(b_i)E_k(b_i)^*)=q^{-k}\phi(E_k(b_i)^*E_k(b_i)).
$$
强星收敛及参考向量态的范数平方表达允许两边取极限，得 (205.2)。证毕。

**定理 205.3（中心化子识别）。** 有 $M_{\widetilde\phi}=N$。

**证明。** 首先 $\mathcal F\subseteq M_{\widetilde\phi}$：对 $a\in\mathcal F$，它规范度数为零、整解析且 $\alpha_{i\beta_c}(a)=a$，故 KMS 条件给 $\phi(a b)=\phi(b a)$ 对所有整解析 $b\in B$；有限路径多项式稠密，再以连续性推广到全 $B$。固定 $a$ 时，两边关于 $b$ 是正常泛函（向量态与固定算子乘法），由弱稠密性推广至全 $M$。对任意固定 $b\in M$，中心化等式关于 $a$ 同样为正常泛函的零条件，所以中心化子超弱闭。定理 205.1 给 $N=\mathcal F''$，故 $N\subseteq M_{\widetilde\phi}$。

反向取 $x\in M_{\widetilde\phi}$。状态在 $\overline\alpha_t$ 下不变，所以对任意 $y\in M$，
$$
\widetilde\phi(\overline\alpha_t(x)y)
=\widetilde\phi(x\overline\alpha_{-t}(y))
=\widetilde\phi(\overline\alpha_{-t}(y)x)
=\widetilde\phi(y\overline\alpha_t(x)).
$$
故每个 $\overline\alpha_t(x)$ 仍在中心化子中；中心化条件超弱闭且线性，因而每个 Fourier 平均 $E_k(x)$ 也在其中。记 $x_k=E_k(x)$，它属于 $M_k$，且取中心化条件中的 $y=x_k^*$ 得
$$
\widetilde\phi(x_kx_k^*)=\widetilde\phi(x_k^*x_k).
$$
与 (205.2) 比较，当 $k\ne0$ 时 $q^{-k}\ne1$，故 $\widetilde\phi(x_k^*x_k)=0$，状态忠实使 $x_k=0$。因此在每对向量 $\eta,\zeta$ 上，连续周期函数 $t\mapsto\langle\eta,\overline\alpha_t(x)\zeta\rangle$ 的所有非零整数 Fourier 系数均消失。由连续周期函数的 Fejér 逼近，该函数恒定；所以 $\overline\alpha_t(x)=x$ 对任意 $t$，即 $x\in N$。证毕。

这同时证明状态限制在 $N$ 上为迹：任意 $x,y\in N$ 均满足上述中心化恒等式。

## 205.3　超有限 II$_1$ 中心化子的因子性

由定理 205.1，$N$ 为有限维代数 $\mathcal F_n$ 的递增并的强闭包。它带有忠实正规归一迹 $\tau=\widetilde\phi|_N$；其在 AF 核 $\mathcal F$ 上的限制恰是第 203 章定理 203.3 的唯一归一化迹。

**定理 205.4（中心化子是超有限 II$_1$ 因子）。** 有 $Z(N)=\mathbb C1$，且 $N$ 为超有限 II$_1$ 因子。

**证明。** 假设 $z\in N$ 为非零、非单位的中央投影。因迹忠实，$0<\tau(z)<1$。定义
$$
\tau_z(x)=\frac{\tau(zx)}{\tau(z)}\qquad(x\in N).
$$
由于 $z$ 中央，对正元 $x$ 有 $\tau(zx)=\tau(zxz)\ge0$，所以 $\tau_z$ 是正规归一化正线性泛函；由迹性及中央性可见它仍为迹。其在 $\mathcal F$ 上的限制是归一化迹，由唯一性须与 $\tau|_{\mathcal F}$ 相同。两正规泛函在弱稠密 $\mathcal F$ 上一致，故在 $N$ 全体上一致。但 $\tau_z(z)=1$ 而 $\tau(z)<1$，矛盾。因此 $N$ 无非平凡中央投影，其中心只能是标量（若有非标量中央自伴元素，谱分解给非平凡中央投影）。

所以 $N$ 为带忠实正规归一迹的有限因子。其有限维子代数 $\mathcal F_n$ 的维数 $d q^{2n}$ 无界且均忠实保留于 $N$，因此 $N$ 不可能是有限维矩阵因子。依有限因子的类型分类，它是 II$_1$ 因子。最后 $\mathcal F_n$ 递增且其并强稠密于 $N$，故超有限。证毕。

在这个中心化子中，模时间作用完全平凡，但整个 $M$ 的模动态明显非平凡（有非零度数一的元素）。这正是下一节非半有限性反证所需要的区别。

## 205.4　整体弱闭代数的因子性与 III 类型

**定理 205.5（边界 KMS 弱闭代数为 III 型因子）。** $M=B''$ 是因子，且不存在忠实正规半有限迹，故为 III 型因子。

**证明。** 若 $x$ 属于 $M$ 的中心，则它与 $M$ 全部元素交换，特别满足中心化条件，所以 $x\in M_{\widetilde\phi}=N$。又 $x$ 与 $N$ 全部元素交换，因此 $x\in Z(N)=\mathbb C1$。这给 $Z(M)=\mathbb C1$，因子性成立。

反证若 $M$ 存在忠实正规半有限迹，则由第 170 章定理 170.1 的半有限迹状态密度表示及定理 170.5，忠实正规状态 $\widetilde\phi$ 的模群可由正密度 $h$ 的虚幂内实现：
$$
\sigma_t^{\widetilde\phi}(x)=h^{it}x h^{-it},\quad h^{it}\in U(M).
$$
其中 $h$ 支撑为一。给任意实 $s,t$，这些虚幂两两交换，因此 $\sigma_s^{\widetilde\phi}(h^{it})=h^{it}$，即每个 $h^{it}$ 位于 $N$。对任意 $x\in N$，$\sigma_t^{\widetilde\phi}(x)=x$，所以 $x$ 与 $h^{it}$ 交换。故 $h^{it}$ 实际属于 $Z(N)$，只可能是标量酉元。于是 $\sigma_t^{\widetilde\phi}$ 对所有 $t$ 恒等，矛盾于第 204 章公式 (204.5) 在非零度数一元素上的非恒等相位（例如取 $t=\pi/\log q$）。因此不存在忠实正规半有限迹。因子类型分类给它为 III 型。证毕。

该证明使用的是半有限模群的具体密度内实现与中心化子的因子性，而不是仅凭非恒等模群断定 III 型；有限矩阵因子的非均匀状态也可有非平凡模群。

至于 III 型中的进一步子分类（例如某个指定 $\mathrm{III}_\lambda$），通常涉及所有忠实正规权的共同模谱等额外不变量。本章只用本态的模谱、周期和中心化子证明了 III 型，并未重新建立这类更强类型判据，故不据此直接标注精确子类型。

## 习题

[查看本章题解](SOLUTIONS.md#第二百零五章)

<div data-mb-exercise="ch205-ex01">

**练习 205.1（非零度数不在中心化子）。** 对 $F_2$，取图边部分等距元 $S_e$。计算 $\widetilde\phi(S_eS_e^*)$ 与 $\widetilde\phi(S_e^*S_e)$，说明 $S_e$ 不是中心化子元素。

</div>

<div data-mb-exercise="ch205-ex02">

**练习 205.2（齐次分量的乘积）。** 若 $x\in M_k,y\in M_{-k}$，证明 $xy$ 和 $yx$ 都属于 $N$。当 $k\ne0$ 时，这是否推出 $x$、$y$ 自身也属于 $N$？

</div>

<div data-mb-exercise="ch205-ex03">

**练习 205.3（有限维核中的秩一迹值）。** 对 $F_3$ 的图规范核，计算第 $n=3$ 层有多少个矩阵块、每块阶数以及任一秩一投影在中心化子迹下的值。

</div>

<div data-mb-exercise="ch205-ex04">

**练习 205.4（中央投影反证）。** 假设 $z\in Z(N)$ 是非平凡投影。写出 $\tau_z$，计算 $\tau_z(z)$ 与 $\tau(z)$，说明唯一归一化迹的哪一项使用在 $\mathcal F$，以及为何可延拓到 $N$。

</div>

<div data-mb-exercise="ch205-ex05">

**练习 205.5（半有限性反证中的关键）。** 假设模群由 $h^{it}$ 内实现。分别证明 $h^{it}\in N$ 和 $h^{it}\in N'$，再说明中心化子因子性如何推出模群恒等。

</div>
