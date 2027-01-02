# 第七十一章　高秩 Weil 表示的显式归一化与不可约分解

本章利用上一章的奇偶行列式比归一化，计算线性坐标变换、二次剪切与 Fourier 变换的显式 Weil 算子。进一步考察全部对称矩阵的剪切算子所给出的共同权空间，结合可逆线性变换在非零向量上的传递性以及 Fourier 作用，证明 $q^m$ 维 Weil 表示的偶、奇分量均不可约，并确定两个加法字符平方类所对应表示的等价关系。

## 71.1 剪切与坐标变换的行列式比

沿用[上一章](70_weil_linearization_by_parity_determinant_ratio.md)的归一 Weil 作用 $\mathcal U_\psi$ 与行列式比 $d$。在 $F^m$ 上记
$$
 Rf(t)=f(-t),\qquad
 C_B f(t)=\psi(-t^\mathsf TBt/2)f(t)
$$
（$B$ 对称），以及未归一的坐标置换 $P_Af(t)=f(A^{-1}t)$（$A\in\operatorname{GL}_m(F)$）。

首先考察 $C_B$。在成对基向量 $e_t^+=\delta_t+\delta_{-t}$ 与 $e_t^-=\delta_t-\delta_{-t}$ 上，由二次型在变号下不变，对应特征值相同。各非零点对在偶、奇行列式中分别贡献相同因子，而零点的偶向量贡献因子一，故
$$
 d(C_B)=1,\qquad \mathcal U_\psi(l_B)=C_B.
 \tag{71.1}
$$

再考察 $P_A$。它在点指标函数基上满足 $P_A\delta_t=\delta_{At}$，故在全空间上为有限集 $F^m$ 的置换矩阵。由于 $A(-t)=-(At)$，它保持奇偶分解；在偶基上为置换矩阵，且固定零点基向量，在奇基上为带符号置换矩阵（若选定点对代表发生换号，指标差向量相应乘以负一）。两个限制行列式均为 $\pm1$，故两者的商等于两者的积；由直和的行列式公式，此积为全空间的行列式。因此
$$
 d(P_A)=\det(P_A)=\operatorname{sgn}(t\mapsto At).
 \tag{71.2}
$$
该置换的符号在奇特征下可用二次字符表示。

**引理。** 对 $A\in\operatorname{GL}_m(F)$，
$$
 \operatorname{sgn}(t\mapsto At)=\eta(\det A),
 \tag{71.3}
$$
其中 $\eta$ 是 $F^\times$ 的二次字符。

**证明。** 等式两端都是从矩阵群到 $\{\pm1\}$ 的同态，所以只须在一组生成元上比较。任意可逆矩阵可通过初等行变换归约到单位阵，因此由初等行加法、单行非零缩放与行交换生成。行交换也可由初等行加法和行缩放构成，例如在对应两坐标上有
$$
 \begin{pmatrix}0&1\\1&0\end{pmatrix}
 =\begin{pmatrix}1&0\\0&-1\end{pmatrix}
  \begin{pmatrix}1&1\\0&1\end{pmatrix}
  \begin{pmatrix}1&0\\-1&1\end{pmatrix}
  \begin{pmatrix}1&1\\0&1\end{pmatrix};
$$
其他坐标保持不变。故只需检查行加法和单行缩放。

行加法矩阵为 $I+bE_{ij}$，$i\ne j$，其行列式为一，而且相应置换的阶整除特征 $p$，因为 $E_{ij}^2=0$、$(I+bE_{ij})^p=I$。$p$ 是奇数，所以置换符号为正一，故与右端相同。

单个坐标以 $a\in F^\times$ 缩放而其他坐标不变时，固定其余坐标得到 $q^{m-1}$ 条互不相交的纤维，每条纤维上均为置换 $x\mapsto ax$。故总置换符号为一维置换符号的 $q^{m-1}$ 次幂；因该指数为奇数，总符号即一维置换符号。一维置换固定零，取 $F^\times$ 的生成元 $u$，令 $a=u^k$，则乘以 $u$ 对应长度 $q-1$ 的循环，乘以 $a$ 是该循环的 $k$ 次幂。循环符号为 $(-1)^{q-2}=-1$，因此乘以 $a$ 的符号为 $(-1)^k=\eta(a)$。而此单坐标缩放的行列式恰为 $a$。故两个生成族上的关系均成立，结论成立。证毕。

因此行列式归一给出
$$
 \boxed{\mathcal U_\psi(g_A)f(t)=
              \eta(\det A)f(A^{-1}t),}
 \tag{71.4}
$$
因为 $d(P_A)=\pm1$，其倒数与自身相同。这与秩一情形的二次字符标量相同。

## 71.2 Fourier 算子的行列式比

记
$$
 \mathcal F_m f(t)=q^{-m/2}\sum_{u\in F^m}\psi(t\cdot u)f(u),
 \qquad \gamma=q^{-1/2}\sum_{z\in F}\psi(-z^2/2).
$$
上一章构造的线性提升将归一化问题化为计算 $d(\mathcal F_m)$。

首先考虑秩一情形。第六十七章得到 $\bigl(\mathcal F_1 C_1\bigr)^3=\gamma\mathcal F_1^2$。由于 $C_1$ 的行列式比为一，两个算子均保持奇偶分解，利用行列式比的乘法及标量一次幂关系，
$$
 d(\mathcal F_1)^3
 =d\big((\mathcal F_1C_1)^3\big)
 =d(\gamma\mathcal F_1^2)
 =\gamma\,d(\mathcal F_1)^2.
$$
因为 $\mathcal F_1$ 可逆、行列式比非零，约去非零平方因子，得到
$$
 d(\mathcal F_1)=\gamma.
 \tag{71.5}
$$
这个推导不要求已知一维 Fourier 矩阵各特征值的重数。

考虑两个具有奇偶分解的空间 $V=V^+\oplus V^-$、$W=W^+\oplus W^-$，其反射分别为 $R_V,R_W$。张量空间的正负部分为
$$
 \begin{aligned}
 (V\otimes W)^+&=(V^+\otimes W^+)\oplus(V^-\otimes W^-),\\
 (V\otimes W)^-&=(V^+\otimes W^-)\oplus(V^-\otimes W^+).
 \end{aligned}
$$
设 $S,T$ 分别保持对应的奇偶分解。对于任意可逆矩阵 $A,B$，有
$\det(A\otimes B)=\det(A)^{\dim B}\det(B)^{\dim A}$；此处矩阵均为复矩阵，分别相似于上三角矩阵，张量积相应对角元素是各原对角元素的两两乘积。对零维空间约定其恒等算子的行列式为一，公式仍成立。将该恒等式分别用于四个张量子空间，记
$$
 \Delta_V=\dim V^+-\dim V^-,\qquad
 \Delta_W=\dim W^+-\dim W^-,
$$
偶空间中两部分的行列式乘积为 $\det(S_+)^{\dim W^+}\det(T_+)^{\dim V^+}\det(S_-)^{\dim W^-}\det(T_-)^{\dim V^-}$，奇空间中的乘积为 $\det(S_+)^{\dim W^-}\det(T_-)^{\dim V^+}\det(S_-)^{\dim W^+}\det(T_+)^{\dim V^-}$（下标表示相应限制）。两式取商，按各行列式整理指数，即得
$$
 d(S\otimes T)=d(S)^{\Delta_W}d(T)^{\Delta_V}.
 \tag{71.6}
$$
式中行列式比相对于各自的反射分解定义。张量积空间的反射取 $R_V\otimes R_W$；其维数差为 $(\dim V^+\dim W^++\dim V^-\dim W^-)-(\dim V^+\dim W^-+\dim V^-\dim W^+)=\Delta_V\Delta_W$。函数空间的两维数差均为一，因此张量积的奇偶维数差也为一。

在自然同构 $\mathbb C^{F^m}\simeq(\mathbb C^F)^{\otimes m}$ 下，$\mathcal F_m=\mathcal F_1^{\otimes m}$，这是因为 $\psi(t\cdot u)=\prod_j\psi(t_j u_j)$，而归一因子也相乘；反射同样是各坐标反射的张量积。故递归运用 (71.6)，并用 (71.5)，得到
$$
 d(\mathcal F_m)=\gamma^m,\qquad
 \boxed{\mathcal U_\psi(J)=\gamma^{-m}\mathcal F_m.}
 \tag{71.7}
$$
因此三类显式实现的归一相位均可由行列式比归一化得到：剪切无需额外标量，坐标变换的标量为行列式的二次字符，Fourier 算子乘以 Gauss 相位的相应负整数次幂。群表示的乘法关系已由第七十章统一证明，无需再次验证高秩生成元之间的全部关系。

## 71.3 高秩奇偶分量的不可约性

记 $\mathcal V^\pm=\{f:f(-t)=\pm f(t)\}$，维数分别为 $(q^m+1)/2,(q^m-1)/2$。与秩一情形相同，取 $\delta_0$ 与非零向量的正负点对的偶、奇指标函数的和与差为基。由于全体辛变换的归一作用都与反射对易，这两个空间都是不变子空间。

**定理。** 对任意 $m\ge1$，$\mathcal V^\pm$ 都是 $\operatorname{Sp}(W,\omega)$ 的不可约复表示。

**证明。** 首先考察所有对称矩阵 $B$ 的剪切 $C_B$。在点 $t$ 处，其共同权是
$$
 B\longmapsto\psi(-t^\mathsf TBt/2) .
$$
对称矩阵空间记为 $\mathcal B=\{B\in M_m(F):B^\mathsf T=B\}$，是有限维 $F$-向量空间。若 $t,u$ 的共同权相同，则对所有 $B\in\mathcal B$ 有 $\psi(-(t^\mathsf TBt-u^\mathsf TBu)/2)=1$。括号所定义的 $F$-线性形式若非零，则连同非零因子 $-1/2$ 仍是到 $F$ 的满射，从而能取到 $\psi$ 不为一的参数，矛盾。故 $t^\mathsf TBt=u^\mathsf TBu$ 对所有 $B$ 成立。分别取 $B=E_{ii}$ 和 $B=E_{ij}+E_{ji}$（$i\ne j$），得到 $t_i^2=u_i^2$ 及 $2t_it_j=2u_iu_j$；由于特征不为二，后式等价于 $t_it_j=u_iu_j$。从而
$$
 tt^\mathsf T=uu^\mathsf T .
$$
若 $t=0$，各个 $u_i^2=0$，故 $u=0$。否则选 $i$ 使 $t_i\ne0$，那么 $u_i=\pm t_i$；由 $u_i u_j=t_i t_j$ 对每个 $j$ 成立，推出 $u=\pm t$，而且所有坐标的符号一致。反过来 $u=\pm t$ 也使全部权相同。故共同剪切权恰由各正负点对及零点确定。

![有限向量空间中正负点对及外积矩阵](assets/ch71-parity-weight-pairs.svg)

图71.1　取 $F=\mathbb F_3,m=2$。九个向量分成零向量及四个非零正负点对。图中各点对的外积矩阵 $tt^\mathsf T$ 在域中计算，四个非零矩阵互异且均不同于零矩阵；它们对应全部不同的共同剪切权。

设 $Y$ 为指定奇偶空间中在全部 $C_B$ 下不变的子空间。对 $\mathcal B$ 的任一加法字符 $\xi$ 定义 $P_\xi=|\mathcal B|^{-1}\sum_{B\in\mathcal B}\overline{\xi(B)}C_B$。由 $C_BC_{B'}=C_{B+B'}$ 及有限阿贝尔群字符正交性，此算子在权 $\xi$ 的共同权空间上为恒等、在不同权空间上为零。且它是保持 $Y$ 的算子的线性组合，故保持 $Y$。在指定奇偶空间中，所有出现的共同权空间均为一维；这些投影之和为恒等算子，于是 $Y$ 必由部分权空间基向量张成。

由 (71.4)，对任意两个非零向量 $t,u$，分别将其扩充为基，并取把第一组基映至第二组基的 $A\in\operatorname{GL}_m(F)$；于是 $At=u$，相应 Weil 算子把权 $\{t,-t\}$ 的基向量映至权 $\{u,-u\}$ 基向量的非零倍。因此全体非零点对构成一个坐标变换轨道，零点为另一轨道。奇空间中任一非零不变子空间必包含一个非零点对的奇基向量，从而包含全部奇基向量，故奇空间不可约。偶空间中，在所有剪切与坐标变换下不变的非零真子空间只有零点直线及全部非零点对偶基向量所张成的空间。

最后考察 (71.7) 的 Fourier 实现。它把 $\delta_0$ 映为非零常值函数，因而权投影产生全部偶空间基向量；另一方面，任意非零点对偶基向量 $e_t^+=\delta_t+\delta_{-t}$ 经 Fourier 后在零点的坐标为 $2\gamma^{-m}q^{-m/2}\ne0$，故投影到零点权空间产生 $\delta_0$。两种候选真子空间均不在 Fourier 作用下保持不变，故偶空间亦不可约。证毕。

$\dim\mathcal V^+\ne\dim\mathcal V^-$，所以这两个不可约表示不等价。此前秩一证明在这里将一元平方推广为矩阵 $tt^\mathsf T$，仍使用相同论证结构：剪切确定权空间、坐标变换在非零点对上传递、Fourier 作用联系零点权空间与非零点对的权空间。

## 71.4 加法字符平方类与 Weil 分量

设 $\psi_c(x)=\psi(cx)$，$c\in F^\times$。若 $c=a^2$ 是平方，取坐标缩放算子 $Q_af(t)=f(at)$。先考察它与三类显式算子的关系。对剪切及 Fourier，
$$
 Q_a C_B^\psi Q_a^{-1}=C_B^{\psi_{a^2}},\qquad
 Q_a\mathcal F_m^\psi Q_a^{-1}=\mathcal F_m^{\psi_{a^2}}.
$$
而 $Q_a$ 与所有坐标变换算子对易，$\gamma_{\psi_{a^2}}=\gamma_\psi$。为证明对任意辛变换均交织，无需预先证明三类算子生成辛群，可直接利用 Heisenberg 共轭关系：对任意 $(x,y,z)$，有
$$
 Q_a\rho_\psi(ax,ay,a^2z)Q_a^{-1}=\rho_{\psi_{a^2}}(x,y,z).
$$
由 $Q_aT_{ax}Q_a^{-1}=T_x$，$Q_aM_{ay}^\psi Q_a^{-1}$ 为乘以 $\psi(a^2 y\cdot t)$ 的算子，且 $\rho_\psi(ax,ay,a^2z)$ 的标量为 $\psi(a^2(z+x\cdot y/2))$，可验证 上述模型恒等式。令 $\sigma_a(v,z)=(av,a^2z)$，由辛形式双线性，(66.1) 两侧中心分量同时乘以 $a^2$，故 $\sigma_a$ 是群自同构（逆为 $\sigma_{a^{-1}}$），且 $\sigma_a\alpha_g=\alpha_g\sigma_a$。记新模型 $\rho'=\rho_{\psi_{a^2}}$，则对任意 $h\in H(W)$，有 $\rho'(h)=Q_a\rho_\psi(\sigma_a(h))Q_a^{-1}$，从而 $Q_a\mathcal U_\psi(g)Q_a^{-1}$ 对 $\rho'(h)$ 作共轭所得为 $\rho'(\alpha_g(h))$。又因 $Q_a$ 保持奇偶分解，两个限制的行列式在共轭下保持不变，故行列式比仍为一。第七十章的唯一性给出 $Q_a\mathcal U_\psi(g)Q_a^{-1}=\mathcal U_{\psi_{a^2}}(g)$，证明同一平方类的两个表示等价，且对应奇偶分量亦等价。

若 $c_0$ 非平方，可利用秩一剪切参数 $B=\operatorname{diag}(1,0,\ldots,0)$ 区分来自 $\psi$ 与 $\psi_{c_0}$ 的表示。对此有
$$
 \operatorname{tr}(C_B)=\sum_{t\in F^m}\psi(-t_1^2/2)
              =q^{m-1}\sqrt q\,\gamma_\psi .
$$
而 $\operatorname{tr}(RC_B)=1$，因为反射只固定零向量，且该处相位为一。于是两个奇偶分量的特征标值为
$$
 \boxed{\chi^\pm_\psi(l_B)=
 \frac{q^{m-1}\sqrt q\,\gamma_\psi\pm1}{2}.}
 \tag{71.8}
$$
将 $\psi$ 换为 $\psi_{c_0}$ 后，由 (68.1) 得 $\gamma_{\psi_{c_0}}=\eta(c_0)\gamma_\psi=-\gamma_\psi$。由于 $q^{m-1}\sqrt q\,\gamma_\psi\ne0$，式 (71.8) 在相应两种平方类下的偶、奇特征标值分别不同，因此同一奇偶类型的两个表示不等价；不同奇偶类型的维数不同，亦不等价。因此四个不可约 Weil 分量两两不等价：其中两个维数为 $(q^m+1)/2$，另外两个维数为 $(q^m-1)/2$。这是该 Weil 表示族的不可约分量分类，而非整个辛群的不可约表示分类。

## 习题

<div data-mb-exercise="ch71-ex01">

设 $m=2,q=5$，证明线性坐标变换 $A=\operatorname{diag}(2,1)$ 所对应置换的符号为负一，求对应的归一化 Weil 算子。

</div>

<div data-mb-exercise="ch71-ex02">

从两个奇偶分解的张量积空间表达出发，证明式 (71.6)。再将其用于一维 Fourier 算子的二重张量，计算 $d(\mathcal F_2)$。

</div>

<div data-mb-exercise="ch71-ex03">

证明在奇特征有限域上，若非零列向量 $t,u\in F^m$ 满足 $tt^\mathsf T=uu^\mathsf T$，则必有 $u=t$ 或 $u=-t$。指出为什么各坐标的符号选择须一致。

</div>

<div data-mb-exercise="ch71-ex04">

取 $q=3,m=2$ 与标准字符 $\psi$。计算偶、奇分量的维数，并用第六十七章计算所得的 $\gamma_\psi=i$ 求式 (71.8) 在秩一剪切上的两个特征标值。将字符换成非平方倍后特征标值如何变化？

</div>

<div data-mb-exercise="ch71-ex05">

设 $c=a^2\ne0$。验证 $Q_a\rho_\psi(ax,ay,a^2z)Q_a^{-1}=\rho_{\psi_c}(x,y,z)$。解释为什么该式连同行列式比的归一化唯一性可以推出 Weil 表示等价，而不需要先证明三类辛变换生成整个辛群。

</div>
