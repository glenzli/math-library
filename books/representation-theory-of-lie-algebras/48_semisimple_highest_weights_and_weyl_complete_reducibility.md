# 第四十八章　复半单李代数的最高权分类与完全可约性

迹零矩阵的基本表示可以由自然模的外幂给出。换成四维辛表示时，第二个基本表示已经要在外幂里取缩并的核。最高权 $a_1\omega_1+a_2\omega_2$ 仍由两个整数标记，但逐个猜测张量模型难以继续。另一条路是先造一个允许降根算子任意作用的模，再让每条简单根链在该停的地方停下。这些秩一条件能否同时把整个模限制在有限维，是本章的核心问题。

## 48.1 从 Cartan 子代数读出秩一条件

设 $\mathfrak g$ 是有限维复半单李代数，即没有非零可解理想。选 Cartan 子代数 $\mathfrak h$，在根系中选正根集 $R^+$ 和简单根 $\alpha_1,\ldots,\alpha_r$。根空间 $\mathfrak g_\alpha$ 是满足 $[H,X]=\alpha(H)X$ 对所有 $H\in\mathfrak h$ 成立的 $X$ 所形成的空间。

**外部输入（复半单李代数的根结构）。** 在这些假设下，$\mathfrak h$ 可交换，$\mathfrak g=\mathfrak n_-\oplus\mathfrak h\oplus\mathfrak n_+$，其中 $\mathfrak n_+=\bigoplus_{\alpha\in R^+}\mathfrak g_\alpha$、$\mathfrak n_-=\bigoplus_{\alpha\in R^+}\mathfrak g_{-\alpha}$，各根空间一维。Killing 形式 $B(X,Y)=\operatorname{tr}(\operatorname{ad}_X\operatorname{ad}_Y)$ 在 $\mathfrak g$ 及 $\mathfrak h$ 上非退化。用 $B|_{\mathfrak h}$ 定义 $T_\alpha\in\mathfrak h$，使 $B(T_\alpha,H)=\alpha(H)$，并在 $\mathfrak h^*$ 上取诱导配对 $(\lambda,\mu)=B(T_\lambda,T_\mu)$。简单余根
$$
h_i=\frac{2T_{\alpha_i}}{(\alpha_i,\alpha_i)}
$$
是 $\mathfrak h$ 的一组基，且每条根在每个 $h_i$ 上取整数值。可取 $e_i\in\mathfrak g_{\alpha_i}$、$f_i\in\mathfrak g_{-\alpha_i}$，使 $(e_i,f_i,h_i)$ 满足标准 $\mathfrak{sl}_2$ 的关系。$\mathfrak n_+$ 由 $e_i$ 生成，$\mathfrak n_-$ 由 $f_i$ 生成。简单根构成根的实张成空间的一组基，每条正根在此基中的系数为非负整数。Weyl 群 $W$ 由根反射生成，简单反射 $s_i(\mu)=\mu-\mu(h_i)\alpha_i$ 已足以生成它，且存在 $w_0\in W$ 将正根集送到负根集。这里采用 Cartan 判据、根空间分解、正根与 Weyl 室的结构结论及简单根生成性质。[Etingof 的 MIT 18.755 讲义，2024 年，§§16.3、19.3–19.4、21.4、22.1–22.2 及定理 24.1](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=102)

记 $Q_+=\sum_i\mathbb Z_{\ge0}\alpha_i$，若 $\lambda-\mu\in Q_+$，写成 $\mu\le\lambda$。令
$$
P=\{\lambda\in\mathfrak h^*:\lambda(h_i)\in\mathbb Z\text{ 对所有 }i\},\qquad
P^+=\{\lambda\in P:\lambda(h_i)\ge0\text{ 对所有 }i\}.
$$
$P$ 是整权格，$P^+$ 中的元素称为支配整权。记 $\omega_i$ 为余根基的对偶基，即 $\omega_i(h_j)=\delta_{ij}$，所以 $P^+$ 的元素恰为 $\sum_i m_i\omega_i$，其中 $m_i$ 是非负整数。若 $\mathfrak g=0$，各组根为空，$P=P^+=\{0\}$。

设 $V$ 为有限维 $\mathfrak g$-模。限制到每个简单根 $\mathfrak{sl}_2$，由第三章定理 3.2 知 $h_i$ 可对角化且有整数特征值。所有 $h_i$ 交换，故可共同对角化，得到 $V=\bigoplus_{\mu\in P}V_\mu$。对 $H\in\mathfrak h$，$X\in\mathfrak g_\alpha$，有
$$
H(Xv)=[H,X]v+X(Hv)=(\alpha(H)+\mu(H))Xv\qquad(v\in V_\mu).
$$
也就是说，根算子把权移动一条根。若 $V$ 非零，在其有限权集中取一个极大权 $\lambda$，再取 $0\ne v\in V_\lambda$，则所有正根算子都杀死 $v$。这样的 $v$ 称为最高权向量。把它限制到每个简单根 $\mathfrak{sl}_2$，第二章的秩一最高权链给出 $m_i=\lambda(h_i)\ge0$ 且 $f_i^{m_i+1}v=0$。这就是每一条简单根链对有限维的必要条件。

## 48.2 先让降根算子自由行动

令 $\mathfrak b=\mathfrak h\oplus\mathfrak n_+$。对任意 $\lambda\in\mathfrak h^*$，定义一维 $\mathfrak b$-模 $\mathbb C_\lambda$，其中 $H$ 按 $\lambda(H)$ 作用、$\mathfrak n_+$ 作用为零。$[\mathfrak b,\mathfrak b]\subseteq\mathfrak n_+$，故这是一个表示。写 $U$ 表示复包络代数，定义
$$
M(\lambda)=U(\mathfrak g)\otimes_{U(\mathfrak b)}\mathbb C_\lambda,\qquad
v_\lambda=1\otimes 1.
$$
这是最高权 $\lambda$ 的 Verma 模。若另一模有一个权为 $\lambda$ 的最高向量 $v$，映射 $u\otimes 1\mapsto uv$ 按张量积关系良定义，把 $M(\lambda)$ 映满 $v$ 生成的子模。

**命题 48.1（Verma 模与唯一简单商）。** $M(\lambda)$ 的权均在 $\lambda-Q_+$ 中，各权空间有限维，最高权空间为 $\mathbb C v_\lambda$。它有唯一极大真子模，记其简单商为 $L(\lambda)$。任意由权为 $\lambda$ 的最高向量生成的简单模都与 $L(\lambda)$ 同构。

**证明。** 第十二章定理 12.1 的 PBW 定理适用于任意有限维复李代数。将负根基元排在 $\mathfrak b$ 的基以前，得到乘法同构 $U(\mathfrak n_-)\otimes_{\mathbb C}U(\mathfrak b)\to U(\mathfrak g)$，它也保持右 $U(\mathfrak b)$ 作用。再与 $\mathbb C_\lambda$ 取张量积，得到 $M(\lambda)\simeq U(\mathfrak n_-)$ 的线性同构。因此 $v_\lambda$ 非零。每个 PBW 词的权是在 $\lambda$ 上减去词中负根对应的正根，只有空词保持 $\lambda$。对固定的差 $\lambda-\mu=\sum_i b_i\alpha_i$，所用正根的个数至多为 $\sum_i b_i$，因为每条正根的简单根系数和至少为一。故每个 $\mu$ 只能有有限多个 PBW 词。

任意子模也按权分解。对其一个向量，支撑中的权只有有限多个，可以选一个 $H\in\mathfrak h$ 分开这些权的取值，再对 $H$ 的作用作多项式插值，将向量投影到各个权分量。若真子模含有最高权分量非零的向量，则经投影得到 $v_\lambda$ 的一个非零倍，进而生成全模。因此所有真子模的和仍没有最高分量，仍为真子模，并包含所有真子模，给出唯一极大真子模。最后应用上述从 $M(\lambda)$ 到最高权生成模的满射，得到简单商的唯一性。

## 48.3 让简单降根链在正确的地方终止

固定 $\lambda\in P^+$，令 $m_i=\lambda(h_i)$。在 $M(\lambda)$ 中，向量
$$
w_i=f_i^{m_i+1}v_\lambda
$$
是非零的，理由是可在负根 PBW 基中取 $f_i$ 作一个基元。$w_i$ 被 $e_i$ 杀死，因为秩一交换公式给
$$
e_i f_i^k v_\lambda
=k(m_i-k+1)f_i^{k-1}v_\lambda .
$$
当 $j\ne i$，$\alpha_j-\alpha_i$ 既非正根也非负根，且不为零，所以 $[e_j,f_i]=0$，$e_jw_i=0$。简单正根向量生成 $\mathfrak n_+$，因此 $w_i$ 是权 $\lambda-(m_i+1)\alpha_i$ 的最高权向量。按命题 48.1 的生成性论证，$U(\mathfrak g)w_i$ 的所有权都不超过 $\lambda-(m_i+1)\alpha_i$，因此没有权 $\lambda$。定义
$$
V^{\mathrm{int}}_\lambda
=M(\lambda)\Big/\sum_i U(\mathfrak g)w_i .
$$
被除去的各子模都没有权 $\lambda$，故其和也没有。于是 $V^{\mathrm{int}}_\lambda$ 非零，仍由最高直线的像生成。下文仍用 $v_\lambda$ 表示生成向量的像。

**命题 48.2（反射把权限制在有限范围）。** $V^{\mathrm{int}}_\lambda$ 是有限维的，其权集合包含在
$$
(\lambda-Q_+)\ \cap\ (w_0\lambda+Q_+)
$$
中。对于任意有限维 $\mathfrak g$-模，同一 Weyl 轨道上的各权重数相同。

**证明。** 在 $V^{\mathrm{int}}_\lambda$ 中，$e_i$ 局部幂零，即对每个给定向量，足够高次的 $e_i$ 将它杀死。对权 $\lambda-\sum_j b_j\alpha_j$ 的向量，反复施加 $e_i$ 会降低差中的 $b_i$，而负的 $b_i$ 不属于允许的权。有限个权分量同时取足够大的次数即可。

对 $f_i$，先看 $\delta_i=\operatorname{ad}(f_i)$。它在 $\mathfrak g$ 上反复降根，而 $\mathfrak g$ 的权只有有限个根和零，故在每个基元上幂零。$\delta_i$ 在 $U(\mathfrak g)$ 上是导子。反复使用 Leibniz 公式后，一个固定乘积的高阶导数的每项必在某个因子上作用足够多次，故 $\delta_i$ 在 $U(\mathfrak g)$ 上局部幂零。对 $u\in U(\mathfrak g)$，由 $f_i u=u f_i+\delta_i(u)$ 归纳得
$$
f_i^N(u v_\lambda)=
\sum_{k=0}^{N}\binom{N}{k}\delta_i^{\,k}(u) f_i^{\,N-k}v_\lambda.
$$
对固定 $u$，取 $b$ 使 $\delta_i^k(u)=0$ 对 $k\ge b$ 成立。如果 $N\ge b+m_i$，则 $k<b$ 的各项都有 $N-k\ge m_i+1$，也为零，因为在商中 $f_i^{m_i+1}v_\lambda=0$。故 $f_i$ 局部幂零。

对非零权向量 $v$（其权记为 $\mu$），它在简单根 $\mathfrak{sl}_2$ 下生成有限维子模。确实，按秩一 PBW，生成子模由 $f_i^a h_i^b e_i^c v$ 张成。$e_i^c v$ 只有有限多个非零，都是 $h_i$ 特征向量；对其中每一个，只有有限个 $f_i$ 幂给出非零结果。因此取到的子模有限维。它的一切 $\mathfrak h$ 权在 $\mu+\mathbb Z\alpha_i$ 中。在这条直线上，一个权由它对 $h_i$ 的取值唯一确定，因为 $\alpha_i(h_i)=2$。秩一完全可约性使 $h_i$ 的特征值关于零对称，故从特征值 $\mu(h_i)$ 得到 $-\mu(h_i)$，对应的权正是 $s_i\mu$。由此权集合在所有简单反射下不变，进而在 $W$ 下不变。

权集合原来包含于 $\lambda-Q_+$，而它在 $w_0$ 下不变，故也包含于 $w_0(\lambda-Q_+)=w_0\lambda+Q_+$。若 $\mu$ 在这两个集合中，则
$$
\lambda-w_0\lambda=(\lambda-\mu)+(\mu-w_0\lambda)
$$
是两个 $Q_+$ 向量的和。在简单根基中，两个向量的每个系数都是非负整数，各自不超过左端对应的固定系数。因此可能的 $\mu$ 只有有限个。每个权空间由 Verma 模的相应有限维权空间取商而得，所以全模有限维。

最后对任意有限维 $\mathfrak g$-模，取 $\mu+\mathbb Z\alpha_i$ 上所有权空间之和。这个有限维空间受简单根 $\mathfrak{sl}_2$ 保持，且 $h_i$ 特征值也逐一确定其中的权。秩一权重数关于零对称，于是 $\mu$ 与 $s_i\mu$ 的重数相等。所有简单反射生成 $W$，给出所述重数不变性。

**定理 48.3（一般复半单李代数的有限维最高权分类）。** 有限维非零简单 $\mathfrak g$-模的同构类，与 $P^+$ 中的权一一对应，对应模为 $L(\lambda)$。

**证明。** 每个非零有限维简单模都有一个支配整最高权向量，且该向量生成它，所以是命题 48.1 的简单商。对每个 $\lambda\in P^+$，非零有限维模 $V^{\mathrm{int}}_\lambda$ 是 $M(\lambda)$ 的商。取其一个简单商，按命题 48.1 它就是 $L(\lambda)$，故为有限维。最后，在 $L(\lambda)$ 中，所有权都被 $\lambda$ 控制，最高权 $\lambda$ 本身出现且只有一条最高直线。不同最高权的模不可能同构。

作为边界，若 $\lambda(h_i)=-1$，则 $L(\lambda)$ 已有一个非零最高向量 $v$。在简单根 $\mathfrak{sl}_2$ 下，等式 $e_if_i^kv=-k^2 f_i^{k-1}v$ 对每个正整数 $k$ 成立。若降链有第一个为零的向量，代入对应的 $k$ 得矛盾。因此该链无穷，且各向量的 $h_i$ 特征值不同，$L(\lambda)$ 无限维。

## 48.4 用 Casimir 拆开一般有限维模

现在已知道每个不可约组成因子的最高权，但一般模还能把几个组成因子粘在一起。第六章的 Casimir 方法可用于这里，只要先证明对一般 $\mathfrak g$，Casimir 的零标量仍恰好对应平凡表示。

令 $\rho=\tfrac12\sum_{\alpha\in R^+}\alpha$。记 $\mathfrak h_{\mathbb R}$ 为各 $h_i$ 的实线性张成。在 $\mathfrak h_{\mathbb R}$ 上，由根分解，
$$
B(H,H)=\operatorname{tr}(\operatorname{ad}_H^2)
=\sum_{\alpha\in R}\alpha(H)^2.
$$
各 $\alpha(h_i)$ 为实整数，而且根张成 $\mathfrak h^*$，所以这个式子对非零实 $H$ 严格为正。故 $B$ 的对偶配对在 $\mathfrak h_{\mathbb R}^*$ 上正定。对支配整权 $\lambda$，有 $(\lambda,\alpha_i)=\lambda(h_i)(\alpha_i,\alpha_i)/2\ge0$，进而 $(\lambda,\rho)\ge0$，因为每条正根是简单根的非负整数线性组合。

**命题 48.4（Killing–Casimir 的最高权标量）。** 取任意 $B$-对偶的两组基 $(b_a),(b^a)$，令 $\Omega=\sum_a b_a b^a\in U(\mathfrak g)$。它是中心元，在 $L(\lambda)$ 上作用为
$$
c_\lambda=(\lambda,\lambda+2\rho).
$$
对 $\lambda\in P^+$，有 $c_\lambda\ge0$，且 $c_\lambda=0$ 当且仅当 $\lambda=0$。

**证明。** 第六章命题 6.1 的收缩方法适用于 Killing 形式。准确地说，张量 $\sum_a b_a\otimes b^a$ 与第二因子作 $B$-收缩后是恒等映射，故无关基。$B$ 的不变性使这个张量在伴随作用下不变，将两因子在 $U(\mathfrak g)$ 中相乘便得中心元。取 $\mathfrak h$ 的对偶基 $(H_j),(H^j)$，每条正根取 $E_\alpha\in\mathfrak g_\alpha$、$F_\alpha\in\mathfrak g_{-\alpha}$，归一化为 $B(E_\alpha,F_\alpha)=1$。不变性给 $B(\mathfrak g_\alpha,\mathfrak g_\beta)=0$ 当 $\alpha+\beta\ne0$，且根空间与 $\mathfrak h$ 正交。于是
$$
\Omega=\sum_j H_j H^j+\sum_{\alpha\in R^+}
   (E_\alpha F_\alpha+F_\alpha E_\alpha).
$$
对最高向量，Cartan 项给 $(\lambda,\lambda)$，每对根项给 $[E_\alpha,F_\alpha]v_\lambda$。对于 $H\in\mathfrak h$，$B([E_\alpha,F_\alpha],H)=B(E_\alpha,[F_\alpha,H])=\alpha(H)$，故 $[E_\alpha,F_\alpha]=T_\alpha$，相应标量是 $(\lambda,\alpha)$。求和便得所写的 $c_\lambda$，中心性将同一标量传到生成模的每个向量。前述正定性及 $(\lambda,\rho)\ge0$ 给出零标量的判别。

**定理 48.5（Weyl 完全可约性定理）。** 任一有限维复 $\mathfrak g$-模的每个子模都有不变补空间。因此有限维复 $\mathfrak g$-模是有限个简单模的直和。

**证明。** 先设 $p:M\to\mathbb C$ 是到平凡模的满射。令 $N$ 足够大，使 $\ker\Omega^N=\ker\Omega^{2N}$。于是 $M=\ker\Omega^N\oplus\operatorname{im}\Omega^N$，因为两者交为零，再用秩零化度。两部分都是子模，而且 $p$ 杀掉 $\operatorname{im}\Omega^N$，所以在 $\ker\Omega^N$ 中仍有 $1$ 的原像。

在 $\ker\Omega^N$ 中按有限维取得一列简单组成因子，此处只取子模与商。$\Omega$ 在各因子上都幂零，所以由命题 48.4，它们的最高权都是零。$L(0)$ 是平凡模，因为平凡模本身是最高权零的简单模。另一方面，$\mathfrak g=[\mathfrak g,\mathfrak g]$。确实，基 $h_i=[e_i,f_i]$ 属于交换子子空间，而对任一非零根 $\alpha$，若 $\alpha(H)\ne0$，则 $X\in\mathfrak g_\alpha$ 有 $X=\alpha(H)^{-1}[H,X]$。因此可用引理 6.3：在所有组成因子都平凡的有限过滤上，作用先下降一层；由完满性，作用由交换子张成，故可迭代使下降层数加倍，直到作用为零。应用于 $\ker\Omega^N$，得到一个 $\mathfrak g$-不变的 $1$ 的原像。

给定非零子模 $U\subseteq V$，在 $\operatorname{Hom}_{\mathbb C}(V,U)$ 上取作用 $(X\cdot A)(v)=X(Av)-A(Xv)$。限制到 $A|_U=sI_U$ 的子空间，所得 $X\cdot A$ 在 $U$ 上为零，故这是子模，且 $A\mapsto s$ 是到平凡模的满射。满射性只需选一个线性回缩。上一步给出不变回缩 $A$ 且 $A|_U=I_U$。于是 $\ker A$ 是所求的不变补空间。$U=0$ 时取整个 $V$，最后对维数归纳即可分解为简单模的直和。

因此，对 $\lambda\in P^+$，命题 48.2 构造的 $V^{\mathrm{int}}_\lambda$ 实际就是 $L(\lambda)$。将它拆成简单因子时，任何因子都必须接收到生成向量 $v_\lambda$ 的非零投影，否则整个生成子模在该因子上的投影都为零。每个非零投影仍是权 $\lambda$ 的最高向量，而原模的最高权空间只有一维，因此只可能有一个因子。这给出 $L(\lambda)$ 的生成关系，由最高权关系加上各个 $f_i^{m_i+1}v_\lambda=0$ 组成。

**例题 48.6（辛李代数中的两条简单根链）。** 在 $\mathfrak{sp}_4(\mathbb C)$ 中沿用第二十三章的 $\epsilon_1,\epsilon_2$ 权坐标。取 $\alpha_1=\epsilon_1-\epsilon_2$、$\alpha_2=2\epsilon_2$，余根在标准实坐标里分别是 $\epsilon_1-\epsilon_2$、$\epsilon_2$。故 $\omega_1=\epsilon_1$、$\omega_2=\epsilon_1+\epsilon_2$，与第二十三章从自然模和原始二次外幂得到的权一致。对 $\lambda=\omega_1+\omega_2=2\epsilon_1+\epsilon_2$，两个简单降根算子在最高向量上各自二次作用为零。沿长根 $2\epsilon_i$ 的反射翻转第 $i$ 个坐标，故在 $C_2$ 的 Weyl 群中可取 $w_0=-I$。于是 $\lambda-w_0\lambda=4\alpha_1+3\alpha_2$，任意权都形如 $\lambda-b_1\alpha_1-b_2\alpha_2$，其中 $0\le b_1\le4$、$0\le b_2\le3$。这个范围来自两张相向的权锥。

此例的 Killing–Casimir 可直接计算。四条正根为 $\epsilon_1-\epsilon_2,2\epsilon_2,\epsilon_1+\epsilon_2,2\epsilon_1$，故 $\rho=2\epsilon_1+\epsilon_2$。在对角坐标 $H(x)=\operatorname{diag}(x_1,x_2,-x_1,-x_2)$ 中，用全部八条根求迹，得 $B(H(x),H(y))=12(x_1y_1+x_2y_2)$。所以权的对偶配对是标准坐标内积的 $1/12$，而 $(\lambda,\lambda+2\rho)=(2\cdot6+1\cdot3)/12=5/4$。

## 习题

[查看本章题解](SOLUTIONS.md#第四十八章)

<div data-mb-exercise="ch48-ex01">

**练习 48.1（辛基本权上的 Casimir）。** 用例题 48.6 的 Killing 形式计算 $\mathfrak{sp}_4(\mathbb C)$ 上最高权为 $\omega_1,\omega_2,2\omega_1$ 的三个简单模的 Casimir 标量。指出哪一个最高权是伴随模的最高权，并说明理由。

</div>

<div data-mb-exercise="ch48-ex02">

**练习 48.2（秩一链在何处没有末端）。** 设 $\mathfrak g$ 有秩至少二，给定 $\lambda(h_1)=-2$、$\lambda(h_2)=1$，其余简单余根的取值为零。设 $v$ 是 $L(\lambda)$ 的最高向量。证明 $f_1^k v$ 对所有 $k\ge0$ 都非零，并算出 $h_1$ 在这些向量上的特征值。为什么第二条简单根上的非负标签不能改变所得无限维结论？

</div>

<div data-mb-exercise="ch48-ex03">

**练习 48.3（两个简单因子分别作用）。** 设 $\mathfrak g=\mathfrak g_1\oplus\mathfrak g_2$，两项均为复半单李代数。证明最高权 $(\lambda_1,\lambda_2)$ 的简单模是 $L_{\mathfrak g_1}(\lambda_1)\otimes L_{\mathfrak g_2}(\lambda_2)$，其中每个因子李代数只作用于对应张量槽。对 $\mathfrak g_1=\mathfrak g_2=\mathfrak{sl}_2$ 及 $(\lambda_1(h),\lambda_2(h))=(2,1)$，列出全部权与重数。

</div>

<div data-mb-exercise="ch48-ex04">

**练习 48.4（把最低端翻到最高端）。** 对 $\lambda\in P^+$，证明对偶模 $L(\lambda)^*$ 的最高权是 $-w_0\lambda$，且最高权重数为一。由此判断 $C_2$ 型每个有限维简单复模是否与其对偶同构。

</div>

<div data-mb-exercise="ch48-ex05">

**练习 48.5（零标量挑出平凡作用）。** 设 $M$ 是任意有限维 $\mathfrak g$-模，$\Omega$ 为命题 48.4 的 Casimir。用命题 48.4 和引理 6.3，证明对每个正整数 $N$，$\ker\Omega^N=M^{\mathfrak g}$，其中 $M^{\mathfrak g}=\{v:Xv=0\text{ 对所有 }X\in\mathfrak g\}$。在这个证明中直接使用组成因子，暂不调用定理 48.5。

</div>
