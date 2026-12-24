# 第七十一章　高秩 Weil 表示的显式相位与奇偶不可约分量

上一章证明任意秩有限 Weil 作用可以通过奇偶行列式比统一提升为真正的酉群表示。这个证明不需要逐一选择生成元相位，却也没有立刻给出这些线性算子的具体公式。可以利用行列式自身的乘法律以及有限集上线性变换的置换符号，算出线性坐标变换、二次剪切与 Fourier 三类算子的精确归一。随后借助全部对称矩阵给出的剪切权重，在任意维数中区分向量的正负点对，并利用坐标变换的传递性证明偶、奇两个空间都是不可约分量。秩一的两个不同维数结论将在这里自然推广到 $q^m$ 维 Weil 空间。

## 71.1 剪切与坐标变换的行列式比

沿用[上一章](70_weil_linearization_by_parity_determinant_ratio.md)的归一 Weil 作用 $\mathcal U_\psi$ 与行列式比 $d$。在 $F^m$ 上记
$$
 Rf(t)=f(-t),\qquad
 C_B f(t)=\psi(-t^\mathsf TBt/2)f(t)
$$
（$B$ 对称），以及未归一的坐标置换 $P_Af(t)=f(A^{-1}t)$（$A\in\operatorname{GL}_m(F)$）。

先看 $C_B$。在成对基向量 $e_t^+=\delta_t+\delta_{-t}$ 与 $e_t^-=\delta_t-\delta_{-t}$ 上，由二次型在变号下不变，相应的乘子相同。各非零点对在偶、奇行列式中恰贡献相同因子，而零点的偶向量贡献一，故
$$
 d(C_B)=1,\qquad \mathcal U_\psi(l_B)=C_B.
 \tag{71.1}
$$

再看 $P_A$。它是有限集 $F^m$ 的置换，保持奇偶空间，并在上述各空间的自然点对基上分别作为置换矩阵和带符号的置换矩阵作用；偶基还含固定的零点。故两个限制的行列式都取 $\pm1$，于是它们的比等于它们的积，恰是全空间上的置换行列式：
$$
 d(P_A)=\det(P_A)=\operatorname{sgn}(t\mapsto At).
 \tag{71.2}
$$
该置换的符号在奇特征下有标准的行列式表达。

**引理。** 对 $A\in\operatorname{GL}_m(F)$，
$$
 \operatorname{sgn}(t\mapsto At)=\eta(\det A),
 \tag{71.3}
$$
其中 $\eta$ 是 $F^\times$ 的二次字符。

**证明。** 左右两边都是从矩阵群到 $\{\pm1\}$ 的同态，所以只须在一个生成族上比较。任意可逆矩阵可经初等行变换归约到单位阵，因此由初等行加法、单行非零缩放与行交换生成。行交换也可由初等行加法和一次行缩放构成，例如在对应两坐标上有
$$
 \begin{pmatrix}0&1\\1&0\end{pmatrix}
 =\begin{pmatrix}1&0\\0&-1\end{pmatrix}
  \begin{pmatrix}1&1\\0&1\end{pmatrix}
  \begin{pmatrix}1&0\\-1&1\end{pmatrix}
  \begin{pmatrix}1&1\\0&1\end{pmatrix};
$$
其他坐标保持不变。故只需要检查行加法和单行缩放。

行加法矩阵为 $I+bE_{ij}$，$i\ne j$，其行列式为一，而且其相应置换的阶整除特征 $p$，因为 $E_{ij}^2=0$、$(I+bE_{ij})^p=I$。$p$ 是奇数，所以置换符号必为正一，与右侧吻合。

单个坐标按 $a\in F^\times$ 缩放，其他坐标不动：整个 $F^m$ 分成 $q^{m-1}$ 个互不相交的纤维，在每条纤维上是相同的一元乘法置换 $x\mapsto ax$。因 $q^{m-1}$ 为奇数，其总符号与一元置换相同。后者固定零，在循环群 $F^\times$ 上，由取一个生成元 $u$ 写 $a=u^k$，就是将长度为 $q-1$ 的循环作 $k$ 次移位。一次移位的符号为 $(-1)^{q-2}=-1$，故 $k$ 次移位的符号为 $(-1)^k=\eta(a)$。而矩阵行列式恰为 $a$，与右侧相符。两个生成族均已验证，得结论。证毕。

因此行列式归一给出
$$
 \boxed{\mathcal U_\psi(g_A)f(t)=
              \eta(\det A)f(A^{-1}t),}
 \tag{71.4}
$$
因为 $d(P_A)=\pm1$，其倒数与自身相同。这与秩一时采用的二次字符相位完全一致。

## 71.2 Fourier 行列式比

记
$$
 \mathcal F_m f(t)=q^{-m/2}\sum_{u\in F^m}\psi(t\cdot u)f(u),
 \qquad \gamma=q^{-1/2}\sum_{z\in F}\psi(-z^2/2).
$$
上一章构造的线性提升使我们只需计算 $d(\mathcal F_m)$。

先看一维。第六十七章得到 $\bigl(\mathcal F_1 C_1\bigr)^3=\gamma\mathcal F_1^2$。由于 $C_1$ 的行列式比为一，且每个算子都保持奇偶分解，利用行列式比的乘法及标量一次幂关系，
$$
 d(\mathcal F_1)^3
 =d\big((\mathcal F_1C_1)^3\big)
 =d(\gamma\mathcal F_1^2)
 =\gamma\,d(\mathcal F_1)^2.
$$
因为 $\mathcal F_1$ 可逆、行列式比非零，可以约去平方，得到
$$
 d(\mathcal F_1)=\gamma.
 \tag{71.5}
$$
这个推导无需额外知道一维 Fourier 矩阵各特征值的重数。

接下来考虑两个具有奇偶分解的空间 $V=V^+\oplus V^-$、$W=W^+\oplus W^-$，反射分别为 $R_V,R_W$。张量空间的正负部分为
$$
 \begin{aligned}
 (V\otimes W)^+&=(V^+\otimes W^+)\oplus(V^-\otimes W^-),\\
 (V\otimes W)^-&=(V^+\otimes W^-)\oplus(V^-\otimes W^+).
 \end{aligned}
$$
设 $S,T$ 分别保持这些空间的奇偶分解。对于任意可逆矩阵 $A,B$，有
$\det(A\otimes B)=\det(A)^{\dim B}\det(B)^{\dim A}$，由三角化并观察张量对角条目的两两乘积可证。将此恒等式展开到上述四个张量部分，令
$$
 \Delta_V=\dim V^+-\dim V^-,\qquad
 \Delta_W=\dim W^+-\dim W^-,
$$
得到
$$
 d(S\otimes T)=d(S)^{\Delta_W}d(T)^{\Delta_V}.
 \tag{71.6}
$$
这里行列式比是相对于各自反射分解定义的。对于函数空间的奇偶分解，差值都是一，而且两个空间张量积后的差值为 $\Delta_V\Delta_W=1$。

在自然识别 $\mathbb C^{F^m}\simeq(\mathbb C^F)^{\otimes m}$ 下，$\mathcal F_m=\mathcal F_1^{\otimes m}$，因为 $\psi(t\cdot u)=\prod_j\psi(t_j u_j)$，而归一因子也相乘；反射同样是各坐标反射的张量积。故递归应用 (71.6)，并用 (71.5)，得到
$$
 d(\mathcal F_m)=\gamma^m,\qquad
 \boxed{\mathcal U_\psi(J)=\gamma^{-m}\mathcal F_m.}
 \tag{71.7}
$$
因此全部三类显式实现的归一相位均已由同一个行列式比原则统一推出：剪切无需相位，坐标变换以行列式的二次字符为标量，Fourier 乘上相应秩的 Gauss 相位逆幂。构造的整个群乘法已经由第七十章统一证明，不需要为高秩的这些算子再次建立全部矩阵关系。

## 71.3 任意秩的偶、奇子空间不可约

记 $\mathcal V^\pm=\{f:f(-t)=\pm f(t)\}$，维数分别为 $(q^m+1)/2,(q^m-1)/2$。像秩一时一样，取 $\delta_0$ 与非零正负点对的偶、奇指标和差为基。由于全体辛变换的归一作用都与反射对易，这两个空间都是不变子空间。

**定理。** 对任意 $m\ge1$，$\mathcal V^\pm$ 都是 $\operatorname{Sp}(W,\omega)$ 的不可约复表示。

**证明。** 首先分析所有对称矩阵 $B$ 的剪切 $C_B$。在点 $t$ 处，其共同权重是
$$
 B\longmapsto\psi(-t^\mathsf TBt/2) .
$$
若两点 $t,u$ 对全部对称矩阵 $B$ 的权重相同，则 $t^\mathsf TBt-u^\mathsf TBu$ 作为对称矩阵空间的线性形式，其值始终落在 $\psi$ 的核中。如果这个线性形式非零，则因为目标为一维域 $F$，它满射，可以取到 $\psi$ 非平凡的值，矛盾。因此该线性形式恒为零。采取只有一个非零对角元的 $B$，得 $t_i^2=u_i^2$；采取仅在 $(i,j),(j,i)$ 处为一的 $B$，得 $2t_it_j=2u_iu_j$，奇特征下即 $t_it_j=u_iu_j$。因此
$$
 tt^\mathsf T=uu^\mathsf T .
$$
如果 $t=0$，各个 $u_i^2=0$，故 $u=0$。否则选 $i$ 使 $t_i\ne0$，那么 $u_i=\pm t_i$；由 $u_i u_j=t_i t_j$ 对每个 $j$ 成立，推出 $u=\pm t$，而且全局符号一致。反过来 $u=\pm t$ 当然使全部权重相同。故共同剪切权重恰区分各个正负点对和零点。

对任何一个在全部剪切算子下不变的子空间，可以使用对有限对称矩阵加法群的字符平均投影，将其分解为各个共同权重分量。和第六十九章一样，在指定的奇空间或偶空间中每个共同权重空间都一维，所以该子空间由相应的一些权重基向量张成。

由 (71.4)，线性坐标变换在全部非零点之间传递（任意非零向量可拓展为一组基，故存在可逆线性变换把它送到任意另一个非零向量），因此在非零正负点对之间也传递。它只给相应基向量带来非零标量或符号。这就说明奇空间不可约；偶空间中，若有真非零不变子空间，则它在此阶段只能是仅有零点基向量，或者包含全部非零偶权重但没有零点权重。

最后用 (71.7) 的 Fourier 实现。它把 $\delta_0$ 送到非零常值函数，因而权重投影产生全部偶空间基向量；反过来任意非零点对偶基向量 $e_t^+=\delta_t+\delta_{-t}$ 经 Fourier 后在零点的坐标为 $2\gamma^{-m}q^{-m/2}\ne0$，故投影到零点权重产生 $\delta_0$。两种候选真子空间都不能保持 Fourier 作用，故偶空间亦不可约。证毕。

$\dim\mathcal V^+\ne\dim\mathcal V^-$，所以这两个不可约表示不等价。此前秩一证明在这里仅将一元平方改为矩阵 $tt^\mathsf T$，而保持了相同的三步思路：剪切区分权重、坐标变换在非零点上传递、Fourier 把零点与非零点连起来。

## 71.4 两个加法字符平方类的区别

设 $\psi_c(x)=\psi(cx)$，$c\in F^\times$。若 $c=a^2$ 是平方，取坐标放缩 $Q_af(t)=f(at)$。可以先从三类显式算子看出这种等价关系。对剪切及 Fourier，
$$
 Q_a C_B^\psi Q_a^{-1}=C_B^{\psi_{a^2}},\qquad
 Q_a\mathcal F_m^\psi Q_a^{-1}=\mathcal F_m^{\psi_{a^2}}.
$$
而 $Q_a$ 与所有坐标变换算子对易，$\gamma_{\psi_{a^2}}=\gamma_\psi$。不过若要证明对任意辛变换均交织，不必预先证明三类算子生成辛群，可直接使用 Heisenberg 共轭：对任意 $(x,y,z)$，有
$$
 Q_a\rho_\psi(ax,ay,a^2z)Q_a^{-1}=\rho_{\psi_{a^2}}(x,y,z).
$$
核对方式是 $Q_aT_{ax}Q_a^{-1}=T_x$，$Q_aM_{ay}^\psi Q_a^{-1}$ 变成乘以 $\psi(a^2 y\cdot t)$，标量也为 $\psi(a^2(z+x\cdot y/2))$。映射 $(v,z)\mapsto(av,a^2z)$ 保持 Heisenberg 群乘法律，且与全部辛自同构对易。因此 $Q_a\mathcal U_\psi(g)Q_a^{-1}$ 对新的 Heisenberg 模型实现同一个 $\alpha_g$，并且仍保持行列式比一（$Q_a$ 保持奇偶分解，共轭不改变两个限制的行列式）。由第七十章的唯一归一性，恰等于 $\mathcal U_{\psi_{a^2}}(g)$。这证明平方类内的 Weil 作用及其奇偶分量分别同构。

若 $c_0$ 非平方，可以使用一个秩一剪切参数 $B=\operatorname{diag}(1,0,\ldots,0)$ 区分来自 $\psi$ 与 $\psi_{c_0}$ 的表示。对它有
$$
 \operatorname{tr}(C_B)=\sum_{t\in F^m}\psi(-t_1^2/2)
              =q^{m-1}\sqrt q\,\gamma_\psi .
$$
而 $\operatorname{tr}(RC_B)=1$，因为反射只固定零向量，且该处的相位为一。于是两奇偶分量的字符值为
$$
 \boxed{\chi^\pm_\psi(l_B)=
 \frac{q^{m-1}\sqrt q\,\gamma_\psi\pm1}{2}.}
 \tag{71.8}
$$
把 $\psi$ 换成 $\psi_{c_0}$ 后，归一二次 Gauss 和变为 $\gamma_{\psi_{c_0}}=\eta(c_0)\gamma_\psi=-\gamma_\psi$，所以对应的偶字符与奇字符都发生非零改变。故同一奇偶类型的不同平方类表示不等价；不同奇偶类型则因维数不同当然不等价。我们由此得到一般有限奇特征辛群的四个互不等价不可约 Weil 分量：两种维数 $(q^m+1)/2$，两种维数 $(q^m-1)/2$。

## 习题

<div data-mb-exercise="ch71-ex01">

设 $m=2,q=5$，证明坐标线性变换 $A=\operatorname{diag}(2,1)$ 的未归一置换符号为负一，求对应的归一 Weil 算子。

</div>

<div data-mb-exercise="ch71-ex02">

从两个奇偶划分的张量积空间写法出发，证明式 (71.6)。再将其用于一维 Fourier 算子的二重张量，计算 $d(\mathcal F_2)$。

</div>

<div data-mb-exercise="ch71-ex03">

证明在奇特征有限域上，若非零列向量 $t,u\in F^m$ 满足 $tt^\mathsf T=uu^\mathsf T$，则必有 $u=t$ 或 $u=-t$。指出为什么等式中的符号是全局一致的。

</div>

<div data-mb-exercise="ch71-ex04">

取 $q=3,m=2$ 与标准字符 $\psi$。计算偶、奇分量的维数，并用上一章的 $\gamma_\psi=i$ 求式 (71.8) 在秩一剪切上的两个字符值。将字符换成非平方倍后会如何？

</div>

<div data-mb-exercise="ch71-ex05">

设 $c=a^2\ne0$。直接核对 $Q_a\rho_\psi(ax,ay,a^2z)Q_a^{-1}=\rho_{\psi_c}(x,y,z)$。解释为什么该式连同行列式比的唯一归一性可以推出 Weil 表示等价，而不需要先证明三类辛变换生成整个辛群。

</div>
