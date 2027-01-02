# 第十六章　广义同调与 Atiyah–Hirzebruch 谱序列

实射影平面胞腔链中的乘 $2$ 在整系数及模 $2$ 系数下诱导不同的同调。当系数由谱给定时，每个胞腔对应的相对同调群可分布于多个总次数。本章利用有限 CW 复形的骨架过滤构造 Atiyah–Hirzebruch 谱序列，识别其第二页与普通胞腔同调，并通过具体例子讨论高阶微分及群扩张。

## 16.1 谱系数与空间对

给定谱 $E$ 和带基点空间 $X$，定义约化广义同调

$$
\widetilde E_n(X)=\pi_n(E\wedge\Sigma^\infty X)\qquad(n\in\mathbb Z).
$$

若原空间没有指定基点，可以加一个新的离散基点，记为 $X_+$，取 $E_n(X)=\widetilde E_n(X_+)$。对带基点的 CW 对 $(X,A)$，令 $E_n(X,A)=\widetilde E_n(X/A)$，这里 $A$ 含基点。

**命题 16.1**　约化谱同调对带基点同伦不变，满足悬挂同构

$$
\widetilde E_{n+1}(\Sigma X)\cong\widetilde E_n(X)
$$

并且对 CW 对有长正合列

$$
\cdots\to\widetilde E_n(A)\to\widetilde E_n(X)\to E_n(X,A)
\longrightarrow\widetilde E_{n-1}(A)\to\cdots.
$$

**证明**　同伦映射诱导稳定范畴中的同一态射，而悬挂为稳定范畴的自等价，故有上述悬挂同构。对 CW 对，包含有同伦延拓性质，其同伦余纤维可取普通商 $X/A$，这是命题 14.6 的带基点版本。悬挂谱函子把带基点同伦余纤维序列送到谱的余纤维序列，再按外部输入 15.2 与 $E$ 作楔积并取同伦群，得到长正合列。

对 $p$ 维球面，悬挂同构给出 $\widetilde E_{p+q}(S^p)\cong\pi_q(E)$。因此每个 $p$ 胞腔在谱的每一个非零同伦次数 $q$ 都对应一个相应次数的相对同调项。与普通胞腔链不同，此时同一总次数可能具有来自不同胞腔维数的过滤商。

## 16.2 骨架过滤与谱序列

**定理 16.2（有限 CW 复形的 AHSS）**　设 $X$ 为以一个 0 胞腔为基点的有限 CW 复形，$E$ 为谱。骨架过滤诱导一个谱序列，满足

$$
E^1_{p,q}=\widetilde E_{p+q}(X^p/X^{p-1}),\qquad
E^2_{p,q}\cong\widetilde H_p(X;\pi_q E),\qquad
d_r:E^r_{p,q}\to E^r_{p-r,q+r-1},
$$

其中约定 $X^{-1}=*$；横次数小于零或大于 $X$ 的维数时，谱序列各项均取零。对过滤

$$
F_p\widetilde E_n(X)=\operatorname{im}\big(\widetilde E_n(X^p)\to\widetilde E_n(X)\big),
$$

有 $E^\infty_{p,n-p}\cong F_p\widetilde E_n(X)/F_{p-1}\widetilde E_n(X)$。

**证明**　用命题 16.1 的各相邻骨架长正合列代替命题 12.1 中的普通同调列，得到双次数相同的精确偶。因此微分、派生过程和有限过滤的收敛证明均可直接应用，即使 $q$ 可能为负。有限性限定 $p$ 的范围；微分沿横次数减小 $r$，故 $r$ 充分大时所有可能的源、靶之一必在该范围之外。

将前一骨架压缩为一点，使同一层各特征圆盘的边界识别为同一基点，故 $X^p/X^{p-1}$ 是由相应维数的球面构成的楔和。在 $p=0$ 时把已选基点作为楔点，其余顶点各贡献一份 $S^0$。有限楔在谱中给出有限直和，由悬挂同构，$E^1_{p,q}$ 正是约化胞腔链群在系数 $\pi_q E$ 下的版本。

对 $p=0$，目标列为零，故 $d_1=0$。对 $p\ge1$，连接态射与下一相对项的自然映射的复合给出 $d_1$。在 CW 余纤维序列中，它由以下稳定映射诱导：

$$
\Sigma^\infty(X^p/X^{p-1})\longrightarrow
\Sigma\Sigma^\infty X^{p-1}\longrightarrow
\Sigma\Sigma^\infty(X^{p-1}/X^{p-2}).
$$

对一个有向的 $p$ 胞腔，特征映射给出一般的空间对映射 $(D^p,S^{p-1})\to(X^p,X^{p-1})$。为用带基点的余纤维连接，先给空间对加不交基点，再将骨架一侧的新增基点送到原来的基点。这样得到空间对之间的带基点映射，且相对商在这两个步骤下保持不变。由连接态射的自然性，该胞腔诱导的稳定映射分解为 $D^p/S^{p-1}$ 到 $\Sigma(S^{p-1}_+)$ 的连接，再由附着映射进入目标。

设 $p\ge2$，投到一个目标 $(p-1)$ 胞腔后，记附着球面到目标球面的分量为 $a:S^{p-1}\to S^{p-1}$。若 $a$ 的像包含目标基点，在边界选择它的一个原像作基点。把圆盘对的新增基点送到这个点，连接态射的自然性将分量写成圆盘对的约化连接 $D^p/S^{p-1}\to\Sigma S^{p-1}$，后接 $\Sigma a$。按外法向在前的方向约定，前一箭头在顶次为 $+1$，因为相对圆盘生成元的边界是定向球面生成元。若 $a$ 的像不包含基点，则它在目标球面的开胞腔内同伦于常值映射。加不交基点后，常值映射通过 $S^{p-1}_+\to S^0$ 分解，该箭头可延拓到 $D^p_+$，所以与圆盘对的连接复合为零，与 $\deg a=0$ 的结论一致。两种情况都得到第七章的度数。它在悬挂谱中是相应的整数倍恒等，因此在 $\pi_q E$ 上按该整数相乘。

对 $p=1$，圆盘的两个定向端点给出终点减起点，若端点为基点则其约化项为零。这样 $E^1$ 的每一行和普通系数为 $\pi_q E$ 的约化胞腔链复形一致，取胞腔链复形的同调即得 $E^2$。有限过滤的稳定商由命题 12.1 的证明得到。

特别地，当 $E=HA$ 时，只有 $q=0$ 一行可能非零。谱序列在 $E^2$ 稳定，每个总次数至多有一个非零过滤商，于是 $\widetilde E_n(X)\cong\widetilde H_n(X;A)$。这在有限 CW 复形上验证了普通系数同调确是 Eilenberg–Mac Lane 谱的同调。对胞腔映射，骨架过滤与以上同一组连接态射相容；任意连续映射可通过胞腔逼近读出同样的自然性。

## 16.3 在实射影平面和两胞腔空间上计算

给 $\mathbb RP^2$ 取第七章的一顶点、一条边和一个面。对 $H\mathbb F_2$，约化谱序列只有 $q=0$ 一行；$E^1_{2,0}$ 与 $E^1_{1,0}$ 都为 $\mathbb F_2$，$d_1$ 为乘 $2$，即为零。所以 $E^2=E^\infty$，得到约化同调在 $1,2$ 次各为 $\mathbb F_2$，其余为零。对于系数谱 $H\mathbb Z$，$d_1$ 成为整数上的乘 $2$，在次数 $2$ 的核为零，而在次数 $1$ 留下 $\mathbb Z/2$。模 $2$ 系数的二次同调类由系数变换后该微分为零而产生。

再设 $P_m=S^1\cup_m D^2$，即第七章沿度数 $m\ge2$ 的映射附着 2 胞腔所得空间，以一个 0 胞腔为基点。取系数谱 $M_\ell$，$\ell\ge2$，即上一章的 Moore 谱。谱序列只有 $p=1,2$ 两列，在 $q<0$ 时为零。第零行的两个群是 $\mathbb Z/\ell$，$d_1:E^1_{2,0}\to E^1_{1,0}$ 为乘 $m$。从第 $2$ 页起，不再存在可能非零的高阶微分。

在总次数一，唯一可能的项为

$$
E^\infty_{1,0}=\operatorname{coker}\big(m:\mathbb Z/\ell\to\mathbb Z/\ell\big)
\cong\mathbb Z/\gcd(m,\ell).
$$

因此 $\widetilde{(M_\ell)}_1(P_m)$ 为该群。亦可由 $S^1\xrightarrow{m}S^1\to P_m$ 的余纤维序列核对：$\widetilde{(M_\ell)}_1(S^1)=\pi_0(M_\ell)=\mathbb Z/\ell$，而 $\widetilde{(M_\ell)}_0(S^1)=\pi_{-1}(M_\ell)=0$，所以该次同调恰为乘 $m$ 的余核。这里不需要先算出 $M_\ell$ 的所有稳定同伦群，因为总次数一只涉及其零次与负次稳定同伦群。

在任意总次数 $n$，上述余纤维列给出
$$
0\to\operatorname{coker}(m:\pi_{n-1}M_\ell\to\pi_{n-1}M_\ell)
\to\widetilde{(M_\ell)}_n(P_m)
\to\ker(m:\pi_{n-2}M_\ell\to\pi_{n-2}M_\ell)\to0 .
$$
这两个端项就是谱序列的第 $1,2$ 列在总次数 $n$ 中的稳定项。左端由一维骨架的包含诱导，因而对应于较低的过滤层。当 $\gcd(m,\ell)=1$ 时，上一章证明每个 $\pi_j(M_\ell)$ 被 $\ell^2$ 消去。写 $a m+b\ell^2=1$，便知乘 $a$ 是乘 $m$ 的逆。因此所有总次数中上述两端都为零，可知 $\widetilde{(M_\ell)}_n(P_m)=0$ 对每个 $n$ 成立。

一个有两个过滤商的例子可取 $E=H\mathbb Z\vee\Sigma H\mathbb Z$，$X=T^2$，并用一顶点、两条边和一个面的分解。谱的系数在 $q=0,1$ 各为 $\mathbb Z$，所以 $E^1$ 只在 $p=1,2$ 的这两行非零，分别为 $\mathbb Z^2$ 和 $\mathbb Z$。环面的胞腔微分为零，得到相同的 $E^2$；由于只剩相邻两列，$r\ge2$ 的微分均为零。在总次数一和三各有一个过滤商，分别给出 $\mathbb Z^2$ 和 $\mathbb Z$。总次数二给出扩张

$$
0\longrightarrow\mathbb Z^2\longrightarrow\widetilde E_2(T^2)
\longrightarrow\mathbb Z\longrightarrow0.
$$

左端来自 $(p,q)=(1,1)$，右端来自 $(2,0)$。取右端生成元的一个提升构造分裂截面，因而 $\widetilde E_2(T^2)\cong\mathbb Z^3$。系数谱的直和分解亦给出相同结论：二次广义同调群为普通约化二次同调群与一次同调群的直和。

**实射影平面上的非分裂扩张**　取 $P=P_2=\mathbb RP^2$ 和系数谱 $M=M_2$。记定义 $M$ 的余纤维列为

$$
\mathbb S\xrightarrow{2}\mathbb S\xrightarrow{i} M
\xrightarrow{\rho}\Sigma\mathbb S .
$$

由第 10.4 节所定义的 Hopf 映射 $S^3\to S^2$ 得稳定映射 $\eta:\Sigma\mathbb S\to\mathbb S$。以下使用第一稳定茎的已知计算 $\pi_1(\mathbb S)\cong\mathbb Z/2$，其生成元为 $\eta$。长正合列中乘 $2$ 在 $\pi_1(\mathbb S)$ 上为零，在 $\pi_0(\mathbb S)=\mathbb Z$ 上为单射。因此 $\pi_0M\cong\mathbb Z/2$ 由 $i$ 生成，$\pi_1 M\cong\mathbb Z/2$ 由 $i\eta$ 生成。 [Hatcher, *Spectral Sequences in Algebraic Topology*, 第 66 页](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf#page=66)

现在 $q=0,1$ 两行的胞腔微分都是 $\mathbb Z/2$ 上乘 $2$。因两非零列相邻，总次数二的稳定项为 $E^\infty_{1,1}=E^\infty_{2,0}=\mathbb Z/2$。要判断扩张，先计算稳定自映射 $2\operatorname{id}_M$。

若 $2\operatorname{id}_M$ 为零，则其余纤维为 $M\vee\Sigma M$，因为零映射的映射锥在基点处取目标与源悬挂的楔和。将定义 $M$ 的余纤维列与 $M$ 作谱楔积，所得余纤维亦等价于 $M\wedge M$。又因 $P$ 是 $S^1\xrightarrow{2}S^1$ 的余纤维，$\Sigma^\infty P\simeq\Sigma M$。将假设得到的谱等价悬挂两次，再用定理 15.2 中的悬挂谱和楔积性质识别两端，就有

$$
\Sigma^\infty(P\wedge P)\simeq
\Sigma^\infty(\Sigma P\vee\Sigma^2P).
$$

用稳定模二上同调运算 $Sq^2$ 检验所假设的等价。这里用到它在稳定映射下自然、与悬挂相容，并且对空间的二次类 $a$ 有 $Sq^2(a)=a\smile a$。 [Hatcher, *Algebraic Topology*, §4.L](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=498)

第 8.6 节给出 $u\in H^1(P;\mathbb F_2)$ 且 $u^2\ne0$。在 $P\times P$ 上，$b=\mathrm{pr}_1^*u\smile\mathrm{pr}_2^*u$ 限制到 $P\vee P$ 为零。对这个 CW 对，限制胞腔上链到子复形是满射，核是商空间 $P\wedge P$ 的约化胞腔上链。因此上同调长正合列给出一个类 $a\in\widetilde H^2(P\wedge P;\mathbb F_2)$，其拉回为 $b$。按第 8.3 节的 Alexander–Whitney 链比较，$b^2=\mathrm{pr}_1^*(u^2)\smile\mathrm{pr}_2^*(u^2)$ 在两个模二顶次同调生成元所对应的积链上取值 $1$。所以 $a^2$ 拉回为非零类，得到 $Sq^2(a)\ne0$。

在 $\Sigma P\vee\Sigma^2P$ 上，二次类都从 $\Sigma P$ 拉回。$\Sigma P$ 没有四次上同调，故这些二次类的 $Sq^2$ 全为零。由自然性，上述稳定等价不可能成立，于是 $2\operatorname{id}_M\ne0$。 [Schwede, *Algebraic versus topological triangulated categories*, 命题 4](https://www.math.uni-bonn.de/~schwede/algebraic_topological.pdf#page=5)

因为 $2\operatorname{id}_M\circ i=i\circ 2=0$，由余纤维的泛性质，所取零同伦使 $2\operatorname{id}_M$ 经余纤维商 $\rho$ 分解。分解中的映射 $\Sigma\mathbb S\to M$ 必须表示 $\pi_1M$ 的非零类，所以 $2\operatorname{id}_M=i\eta\rho$。再对与 $M$ 作谱楔积的余纤维列取同伦群，得到

$$
0\longrightarrow\pi_1 M
\xrightarrow{(i\wedge1)_*}\pi_1(M\wedge M)
\xrightarrow{(\rho\wedge1)_*}\pi_0 M\longrightarrow0.
$$

取 $x\in\pi_1(M\wedge M)$ 提升右端的生成元 $[i]$。在第一谱因子上作用 $2\operatorname{id}_M=i\eta\rho$，便得到

$$
2x=(i\wedge1)_*([i\eta])\ne0,
$$

因为 $(\eta\wedge1)\circ(\Sigma i)=i\eta$，且左箭头是单射。中间群有四个元素，$x$ 的阶为四，故 $\widetilde{(M_2)}_2(P)\cong\pi_1(M\wedge M)\cong\mathbb Z/4$。左箭头对应一骨架 $S^1\to P$，所以计算所得的过滤是 $0\subset 2(\mathbb Z/4)\subset\mathbb Z/4$。

**复射影平面上的非零 $d_2$**　取 $X=\mathbb{CP}^2$，即 $\mathbb C^3$ 的一维复子空间所成的空间，拓扑取自单位球面按相位取商。它是紧 Hausdorff 空间，因为把单位向量 $z$ 对应到正交投影 $zz^*$，给出从该紧商到 Hermitian 矩阵空间中其像的连续双射。取 $\mathbb{CP}^1\cong S^2$ 为末坐标为零的子空间，以第 10.4 节的 Hopf 映射所用识别为准。四维胞腔的特征映射从 $D^4\subset\mathbb C^2$ 出发，将 $(z_1,z_2)$ 送到齐次坐标 $[z_1:z_2:\sqrt{1-|z_1|^2-|z_2|^2}]$。在开圆盘上除以末坐标，给出到仿射图 $\mathbb C^2$ 的同胚。在边界上则将 $(z_1,z_2)\in S^3$ 送到 $[z_1:z_2]\in\mathbb{CP}^1$，正是 Hopf 映射。附着所得的紧空间到 $X$ 连续双射，故给出以 $\mathbb{CP}^1$ 为二骨架的胞腔分解。

以球谱为系数时，约化谱序列只有第 $2,4$ 两列，所以 $d_1=0$。按命题 12.1，计算 $d_2=j^2k^2$ 时，先取四维胞腔相对同调项的连接同态，再将所得类提升至二维骨架。这里 $X^2=X^3=\mathbb{CP}^1$，该提升由恒等同构给出，且 $X^2/X^1=S^2$。由此 $d_2$ 在 $(4,0)$ 处就是余纤维列 $S^3\to S^2\to X$ 所给的连接

$$
\widetilde{\mathbb S}_4(S^4)=\mathbb Z
\xrightarrow{\;\partial\;}
\widetilde{\mathbb S}_3(S^2)=\mathbb Z/2.
$$

商 $X/X^2=S^4$ 到 $\Sigma S^2$ 的连接映射是附着映射的悬挂，所以 $d_2(1)=\eta$。源端在下一页的项为 $2\mathbb Z$，目标端的对应项为零。对 $r\ge3$ 不再有可能非零的高阶微分，故 $E^\infty_{4,0}=2\mathbb Z$、$E^\infty_{2,1}=0$。总次数三的另一项在 $(4,-1)$，也因 $\pi_{-1}\mathbb S=0$ 而为零，于是 $\widetilde{\mathbb S}_3(\mathbb{CP}^2)=0$。

本章诸例表明，骨架过滤所诱导的谱序列需分别计算各页微分与稳定页之后的扩张。谱的余纤维序列、系数谱及有限过滤的精确偶构造，也是研究稳定 $\infty$-范畴与凝聚谱的相关基础。 [Math Library《范畴论》第 20 章](https://github.com/glenzli/math-library/blob/0decbf8f465562ab9b288fe4ae53bd0e64c90e66/books/category-theory/20_stable_infinity_categories_and_spectra.md) · [Hatcher, *Spectral Sequences in Algebraic Topology*, §1.1, General Homology Theories](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf#page=18)

## 练习

<div data-mb-exercise="generalized-sphere-shift">

**练习 16.1**　对任意谱 $E$ 与整数 $n$，用胞腔谱序列计算 $\widetilde E_n(S^d)$，其中 $d\ge1$。用悬挂同构复核结果。

</div>

<div data-mb-exercise="generalized-moore-coprime">

**练习 16.2**　若 $m$ 与 $\ell$ 互素，在 $P_m$ 的 $M_\ell$ 系数谱序列的 $q=0$ 行，$E^2_{1,0}$ 与 $E^2_{2,0}$ 分别是什么？由此能确定哪个最低的正次同调群？

</div>

<div data-mb-exercise="ahss-moore-split-comparison">

**练习 16.3**　仍取 $P=\mathbb RP^2$，改用系数谱 $E'=H\mathbb F_2\vee\Sigma H\mathbb F_2$。求总次数二的稳定项和 $\widetilde E'_2(P)$，并与 Moore 谱系数的计算比较。

</div>

[查看第十六章解答](SOLUTIONS.md#第十六章)
