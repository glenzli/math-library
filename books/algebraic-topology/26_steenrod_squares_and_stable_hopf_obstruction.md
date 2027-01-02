# 第二十六章　Steenrod 平方与稳定 Hopf 附着障碍

悬挂后的普通上同调环可能无法区分具有不同附着映射的空间。Steenrod 平方是模二上同调中的一族稳定运算，其中第一平方即上一章的 Bockstein。本章列出所需基本性质，计算实、复射影空间的 Steenrod 平方，并证明复射影平面的 Hopf 附着映射在任意正次悬挂后仍非零伦。

## 26.1　Steenrod 平方的基本性质

本章引用 Steenrod 平方的经典存在定理，**不**从链级构造杯积的高阶同伦。所用结论可见 [Hatcher，《Algebraic Topology》§4.L](https://pi.math.cornell.edu/~hatcher/AT/ATch4.4.pdf#page=69)。对模二类 $\alpha\in H^d(X;\mathbb F_2)$，第 $i$ 个运算记作 $\operatorname{Sq}^i\alpha\in H^{d+i}(X;\mathbb F_2)$。其中 $d$ 为输入类的次数，$i$ 为运算的次数；二者一般不同。以下只需要这些性质：

1. 各 $\operatorname{Sq}^i$ 可加，并与连续映射的拉回交换。
2. $\operatorname{Sq}^0\alpha=\alpha$，$\operatorname{Sq}^i\alpha=0$ 若 $i>d$，而 $\operatorname{Sq}^d\alpha=\alpha^2$。
3. 乘积规则（Cartan 公式）为
   $$
   \operatorname{Sq}^i(\alpha\smile\gamma)
   =\sum_{j=0}^{i}\operatorname{Sq}^j\alpha\smile\operatorname{Sq}^{i-j}\gamma .
   \tag{26.1}
   $$
4. 约化悬挂同构 $\sigma:\widetilde H^d(X;\mathbb F_2)\to\widetilde H^{d+1}(\Sigma X;\mathbb F_2)$ 与每个 $\operatorname{Sq}^i$ 交换。
5. $\operatorname{Sq}^1=\beta_2$，其中 $\beta_2$ 正是上一章的模四提升连接。

例如：一维类的 $\operatorname{Sq}^1$ 等于杯平方；二维类的杯平方由其最高平方 $\operatorname{Sq}^2$ 给出。若将二维类悬挂为三维，由稳定性，原来的 $\operatorname{Sq}^2$ 与悬挂相容，但不再等于该三次类的杯平方。

## 26.2　射影空间上的 Steenrod 平方

**命题 26.1（射影空间的公式）。** 取整数 $n\ge1$ 及 $i,j\ge0$。对上一章 $\mathbb{RP}^n$ 的一次生成元 $x$，有
$$
\operatorname{Sq}^i(x^j)=\binom ji x^{j+i},
\tag{26.2}
$$
约定 $i>j$ 时二项系数为零，并将系数模二化；超过截断次数的幂为零。对 $\mathbb{CP}^n$ 的二次生成元 $u$，则
$$
\operatorname{Sq}^{2i}(u^j)=\binom ji u^{j+i},
\qquad \operatorname{Sq}^{2i+1}(u^j)=0 .
\tag{26.3}
$$

**证明。** 对所有次数的运算取形式和，记总平方为 $\operatorname{Sq}=\sum_{i\ge0}\operatorname{Sq}^i$；对给定齐次输入，不稳定性保证此和为有限和。由 Cartan 公式可知总平方保持乘积。对 $x$ 仅有 $\operatorname{Sq}(x)=x+x^2$，因此 $\operatorname{Sq}(x^j)=(x+x^2)^j$；取相应输出次数的齐次分量得到（26.2）。

复射影空间的胞腔结构可如下逐次构造。单位向量 $z$ 的 Hermitian 投影矩阵 $zz^*$ 仅依赖其复直线，故给从单位球面商 $\mathbb{CP}^k$ 到 Hermitian 矩阵空间中其像的连续双射；紧性及目标 Hausdorff 性说明该商为紧 Hausdorff 空间。在 $k\ge1$ 时取特征映射
$$
D^{2k}\longrightarrow\mathbb{CP}^k,\qquad (z_1,\ldots,z_k)\longmapsto [z_1:\cdots:z_k:\sqrt{1-\sum_{i=1}^k|z_i|^2}] .
$$
开圆盘的像是末坐标非零的仿射图，归一化末坐标为正实数给出连续逆；圆盘边界的像在 $\mathbb{CP}^{k-1}$ 中。因而将闭盘沿此边界映射附着到 $\mathbb{CP}^{k-1}$ 后得到到 $\mathbb{CP}^k$ 的连续双射，紧性保证为同胚。由 $\mathbb{CP}^0=*$ 归纳，得到在每个偶次 $0,2,\ldots,2n$ 恰有一个胞腔的 CW 结构，各奇次无胞腔。据此模二上同调在上述偶次数均为一维，其余次数为零。以一个复超平面的模二对偶为 $u$，取 $j$ 个横截相交的复超平面，并与一个横截于一点的复射影 $j$ 平面配对，由上一章实射影空间所用的 Thom 类相乘公式，得到 $H^*(\mathbb{CP}^n;\mathbb F_2)=\mathbb F_2[u]/(u^{n+1})$。奇次为零，故 $\operatorname{Sq}^1u=0$，最高平方 $\operatorname{Sq}^2u=u^2$，其他正次运算值为零。于是总平方是 $u+u^2$，展开并按输出次数归类即得（26.3）。$\square$

维数参数 $n=0$ 时，两种射影空间都只是一个点；其上同调只有零次的 $\mathbb F_2$，没有正次生成元。此时 $\operatorname{Sq}^0$ 是恒等，所有正次平方运算均为零。

例如 $\operatorname{Sq}^1(x^3)=x^4$，也与（25.4）的模四计算一致；而在复射影空间，$\operatorname{Sq}^2(u^2)=0$，由 Cartan 公式，$u^2$ 的两个同度贡献在模二系数下相消，而非简单乘以 $u$。

## 26.3　Hopf 附着映射的稳定非零性

**定理 26.2（悬挂后的区分）。** 对每个 $s\ge1$，$\Sigma^s\mathbb{CP}^2$ 与 $S^{2+s}\vee S^{4+s}$ 有同构的普通模二上同调环，但不可能同伦等价。Hopf 附着映射 $\eta:S^3\to S^2$ 的任意正次悬挂都不零伦。

**证明。** 悬挂同构给这两个空间的正次上同调仅在 $2+s,4+s$ 各有一个生成元。由于 $2(2+s)>4+s$，所有正次杯积都为零，故其上同调环同构。令前者的低次数生成元为 $\sigma^s u$，由悬挂相容和最高平方性质，
$$
\operatorname{Sq}^2(\sigma^s u)=\sigma^s(u^2)\ne0.
\tag{26.4}
$$
后者的低次生成元由压缩高维球面所得的投影 $S^{2+s}\vee S^{4+s}\to S^{2+s}$ 拉回。由自然性，其 Steenrod 平方为低维球面上相应运算值的拉回，而低维球在 $4+s$ 次的群为零。若两个空间同伦等价，同伦等价诱导的上同调同构须将唯一的非零低次类相互对应，且与该运算相容，矛盾。

为识别附着映射，取 $\mathbb{CP}^2$ 的特征映射 $D^4\subset\mathbb C^2\to\mathbb{CP}^2$：
$$
(z_1,z_2)\ \longmapsto\
[z_1:z_2:\sqrt{1-|z_1|^2-|z_2|^2}] .
$$
开圆盘同胚于末坐标非零的复二维仿射图；边界对应末坐标为零的 $\mathbb{CP}^1$，附着映射即 $(z_1,z_2)\mapsto[z_1:z_2]$ 的 Hopf 映射。由此 $\mathbb{CP}^2$ 可识别为该附着映射的映射锥。这里需使用**空间层次**的悬挂与同伦余纤维相容性，而非只使用谱的稳定余纤维。在本例的带基点有限 CW 空间中，可取保基点胞腔映射代表（若需，使用相对基点的胞腔逼近）。普通映射锥中从源基点到锥顶的区间为可缩子复形，其包含具有同伦延拓性质；将区间在自身内收缩至基点，并将这一同伦延拓到整个映射锥。末态在该区间上为常值，故经商给出压缩映射的同伦逆；将延拓同伦与商映射复合时，它在该区间上始终为常值，故相应同伦也经商下降。这样压缩该区间不改变同伦类型，得到约化映射锥 $Y\cup_f CX$，这里 $CX$ 为约化锥。对于该约化锥，与 $S^1$ 作楔积时可直接以紧 Hausdorff 商拓扑比较两个商空间：把各基点柱、锥顶及悬挂的两端同时识别，所得附着与先将源、目标悬挂，再沿悬挂映射附着约化锥的识别完全相同。因此约化悬挂与该约化映射锥交换，并保留同伦类型。若 $\Sigma^s\eta$ 零伦，则其同伦余纤维（亦即映射锥）同伦等价于目标球面与源悬挂球面的楔和，即上述两个球面的楔和。这与前述 Steenrod 平方计算矛盾。$\square$

因此普通上同调环的同构不必保持 Steenrod 平方。上述非零稳定运算给出悬挂后附着映射非零伦的障碍。

## 26.4　习题

<div data-mb-exercise="ch26-ex01">

**1.** 对 $\mathbb{RP}^6$ 分别算 $\operatorname{Sq}^i(x^3)$ 与 $\operatorname{Sq}^i(x^4)$ 的所有正次结果，指出哪些项因二项系数为偶数而零，哪些项因顶维截断而零。

</div>

<div data-mb-exercise="ch26-ex02">

**2.** 在 $\mathbb{CP}^4$ 分别计算 $u^2$ 和 $u^3$ 的总平方；特别区分 $\operatorname{Sq}^2(u^2)$ 与 $\operatorname{Sq}^4(u^2)$。

</div>

<div data-mb-exercise="ch26-ex03">

**3.** 在 $\mathbb{RP}^4\times\mathbb{CP}^2$ 令 $x,u$ 分别从两个投影拉回。算 $\operatorname{Sq}^2(x^2u)$ 并说明两个可能非零项为何不能相消。

</div>

<div data-mb-exercise="ch26-ex04">

**4.** 设 $s\ge1$。证明任意连续映射 $f:\Sigma^s\mathbb{CP}^2\to S^{2+s}$ 在 $H^{2+s}(-;\mathbb F_2)$ 上的拉回都为零。据此说明低维球 $\Sigma^s\mathbb{CP}^1$ 不能是该空间的回缩子空间。

</div>

<div data-mb-exercise="ch26-ex05">

**5.** $\mathbb{CP}^2$ 和 $S^2\vee S^4$ 在悬挂前的普通模二环可用杯积区分。说明悬挂一次后原平方去了哪里，并用所得到的运算区分 $\Sigma\mathbb{CP}^2$ 与 $S^3\vee S^5$。

</div>

[本章习题解答](SOLUTIONS.md#第二十六章)
