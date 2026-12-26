# 第五十五章　改变每个状态的相对权重以后行列式点过程是否仍封闭：外场核变换与固定点数条件律

上一章利用多元生成多项式证明有限 DPP 具有实稳定性并给出子区域点数的谱 Bernoulli 和表示。本章讨论另一种改变概率分布的方式：对随机子集中的每个元素乘一个正的相对权重，再重新归一化。这种外场加权不需要原核严格收缩，并且可以给出一个显式新核。随后将其应用于所有点统一加权及固定点数条件律；尤其需要区分外场加权（仍为 DPP）和固定点数条件化（一般不再具有同一类 Hermitian 核）。

## 55.1　外场加权及归一化常数

设 $K$ 为有限集 $E=\{1,\ldots,n\}$ 上的 Hermitian 半正定收缩核，$X$ 为其 DPP。固定严格正权 $d_i>0$，记 $D=\operatorname{diag}(d_1,\ldots,d_n)$。定义新的随机子集 $X_d$ 的精确集合概率

$$
 \mathbb P_d(X_d=S)=
   \frac{\mathbb P(X=S)\prod_{i\in S}d_i}{G_K(d)},
               \qquad S\subseteq E .
 \tag{55.1}
$$

分母由原生成多项式定义为 $\mathbb E\prod_{i\in X}d_i$，它有限且严格正（原概率总和一，每个子集因子正）。新的概率生成多项式满足

$$
 G_d(z)=G_K(d_1z_1,\ldots,d_nz_n)/G_K(d).
 \tag{55.2}
$$

由第54章实稳定性，所有 $d_i>0$ 保持复上半平面的虚部符号，所以 $G_d$ 亦实稳定。不过这一代数结论本身并不足以证明新生成多项式来自某个 Hermitian 半正定收缩核，下面将直接构造这样的核。

## 55.2　对任意半正定收缩核的外场变换

令

$$
 M=I-K+K^{1/2}D K^{1/2}.
 \tag{55.3}
$$

这是正定矩阵。证明：若 $d_{\min}=\min_i d_i>0$，由合同变换保持半正定顺序，

$$
 M\succeq I-K+d_{\min}K
      =I+(d_{\min}-1)K\succeq\min(1,d_{\min})I.
$$

最后一步利用 $0\preceq K\preceq I$，对 $d_{\min}\ge1$ 和 $d_{\min}\le1$ 两种符号分别成立。所以即使 $K$ 有零或一本征值，也可取 $M^{-1}$。

**定理 55.1（外场加权的显式 DPP 核）。** 概率律 (55.1) 仍为 DPP，可取新核

$$
 K_d=D^{1/2}K^{1/2}M^{-1}K^{1/2}D^{1/2}.
 \tag{55.4}
$$

**证明。** 首先设 $V=D^{1/2}K^{1/2}M^{-1/2}$，则 $K_d=VV^*$ 半正定。又

$$
 V^*V=M^{-1/2}K^{1/2}DK^{1/2}M^{-1/2}
      \preceq M^{-1/2}MM^{-1/2}=I
$$

因为 $M-K^{1/2}DK^{1/2}=I-K\succeq0$。故 $V$ 的算子范数不超过一，得到 $VV^*\preceq I$，所以 $K_d$ 是合法核。

再令 $Z=\operatorname{diag}(z)$。由 (54.3) 与 (55.2)，

$$
 \begin{aligned}
 G_d(z)&=\frac{\det(I-K+K^{1/2} D^{1/2}Z D^{1/2}K^{1/2})}
                  {\det M}\\
       &=\det[I+V^*(Z-I)V]
        =\det[I+(Z-I)VV^*].
 \end{aligned}
$$

第二个等号通过在矩阵行列式内以 $M^{-1/2}$ 对称合同变换，第三个用 Sylvester 恒等式。最后恰是 $K_d$ 的 DPP 生成多项式 (54.2)。因为有限生成多项式的系数就是精确集合概率，所以概率律相同。证毕。

此公式避免了含 $I-K$ 逆矩阵而在投影核上失效的问题。若原核是秩 $r$ 的投影，原点数恒为 $r$，外场加权并不改变允许支撑的子集大小，因此新核也有确定秩数；由方差公式 $\operatorname{tr}(K_d-K_d^2)=0$ 与收缩性，知每个本征值属于 $\{0,1\}$，故新核仍为秩 $r$ 的投影。

## 55.3　统一外场对谱本征值的作用及点数倾斜

取 $D=tI$，$t>0$，此时 $M=I+(t-1)K$ 与 $K$ 交换，新核简化为

$$
 K_t=tK[I+(t-1)K]^{-1}.
 \tag{55.5}
$$

若原本征值为 $\theta\in[0,1]$，新本征值恰为

$$
 \theta(t)=\frac{t\theta}{1-\theta+t\theta}.
 \tag{55.6}
$$

端点零和一保持不变；若 $0<\theta<1$，则 $\theta(t)$ 随 $t$ 严格增加，并在 $t\downarrow0$ 时趋零、$t\to+\infty$ 时趋一。谱 Bernoulli 参数以同一外场调整，正是对点数乘 $t^{|X|}$ 所产生的指数倾斜。

记 $N=|X|$，令 $\eta=\log t$，定义

$$
 \Phi(\eta)=\log G_K(e^\eta,\ldots,e^\eta)
          =\sum_{\ell=1}^n\log(1-\theta_\ell+\theta_\ell e^\eta).
$$

直接微分给

$$
 \Phi'(\eta)=\sum_\ell\theta_\ell(e^\eta)
                          =\mathbb E_\eta N,\qquad
 \Phi''(\eta)=\sum_\ell \theta_\ell(e^\eta)
                            [1-\theta_\ell(e^\eta)]
                         =\operatorname{Var}_\eta N .
 \tag{55.7}
$$

若原过程存在至少一个本征值严格介于零与一，方差对任何有限 $\eta$ 都严格正，所以 $\Phi'$ 连续严格增加。设 $d$ 个本征值一、$r$ 个本征值在开区间 $(0,1)$。由端点极限，$\Phi'$ 的值域为 $(d,d+r)$。因此对这个区间的任意实目标平均点数，都存在唯一有限外场 $\eta$ 匹配该期望。这不是固定点数条件化：除了 $r=0$ 的确定计数情形，同一外场下仍有非零点数方差。

## 55.4　严格收缩情形的固定点数条件律

若 $K\prec I$，第五十二章建立了 $L$-ensemble 表示

$$
 L=K(I-K)^{-1}\succeq0,\qquad
 \mathbb P(X=S)=\frac{\det L_{SS}}{\det(I+L)}.
 \tag{55.8}
$$

固定整数 $k$ 使 $\mathbb P(N=k)>0$，则条件概率为

$$
 \mathbb P(X=S\mid N=k)
   =\frac{\det L_{SS}}{\sum_{|T|=k}\det L_{TT}}
      \qquad(|S|=k).
 \tag{55.9}
$$

设 $L$ 的本征值为 $\ell_1,\ldots,\ell_n\ge0$。由主子式展开及谱分解，对一个形式变量 $z$，

$$
 \det(I+zL)=\sum_{T\subseteq E}z^{|T|}\det L_{TT}
            =\prod_{\nu=1}^n(1+z\ell_\nu).
$$

比较 $z^k$ 系数，(55.9) 的归一化分母为第 $k$ 个基本对称多项式

$$
 e_k(\ell_1,\ldots,\ell_n)=
             \sum_{1\le i_1<\cdots<i_k\le n}
                      \ell_{i_1}\cdots\ell_{i_k}.
 \tag{55.10}
$$

$k=0$ 时按约定为一，而 $k>\operatorname{rank}L$ 时为零，对应零概率条件不可使用。对任意正 $t$，统一外场给每个大小为 $k$ 的子集乘同一个 $t^k$，所以条件律 (55.9) 在此加权下不变。这样的固定点数概率模型通常称为 $k$-DPP；本书此前使用的普通 DPP 则指有单个 Hermitian 半正定收缩包含核的模型。两类概念存在联系，但并不能自动视为同一种表示。

## 55.5　固定点数条件化未必仍有 Hermitian 包含核

考虑五点上的原核 $K=\frac12 I_5$。其普通 DPP 是五个独立公平 Bernoulli 位置，条件 $N=2$ 下分布变为十个二元素子集上的均匀分布。我们将证明这一个条件律无法由任何五点 Hermitian 半正定收缩包含核表示。

**命题 55.2（固定大小条件律的非 DPP 实例）。** 五点上的均匀二元素子集分布不存在 Hermitian 半正定收缩核 $H$ 使其具有普通 DPP 的包含概率。

**证明。** 若存在 $H$，由固定点数 $N=2$ 及谱 Bernoulli 的方差公式，

$$
 \operatorname{tr}H=2,\qquad\operatorname{tr}(H-H^2)=0.
$$

每个本征值 $\lambda\in[0,1]$ 满足 $\lambda(1-\lambda)\ge0$，故全部本征值为零或一，$H$ 必为秩二正交投影。写 $H=UU^*$，其中 $U$ 是 $5\times2$ 满足 $U^*U=I_2$ 的矩阵，令 $u_i$ 为其各行。由均匀二元素子集概率，

$$
 H_{ii}=\mathbb P(i\in X)=\frac25,\qquad
 H_{ii}H_{jj}-|H_{ij}|^2=\mathbb P(i,j\in X)=\frac1{10}
                                      \quad(i\ne j).
$$

所以 $\|u_i\|^2=2/5$ 且 $|H_{ij}|^2=4/25-1/10=3/50$。令 $v_i$ 为将行 $u_i$ 共轭转置再乘 $\sqrt{5/2}$ 所得的单位列向量，均属于 $\mathbb C^2$。则任意不同 $i,j$ 满足

$$
 |v_i^*v_j|^2=(5/2)^2|H_{ij}|^2=\frac38.
$$

考虑五个 $2\times2$ traceless Hermitian 矩阵
$B_i=v_i v_i^*-I_2/2$。它们位于实维数三的内积空间（内积 $\langle A,B\rangle=\operatorname{tr}(AB)$）。各自与彼此的内积为

$$
 \operatorname{tr}(B_i^2)=\frac12,\qquad
 \operatorname{tr}(B_iB_j)=|v_i^*v_j|^2-\frac12
                         =-\frac18\quad(i\ne j).
$$

于是这五个向量的 Gram 矩阵就是

$$
 \frac58 I_5-\frac18\mathbf1\mathbf1^{\mathsf T},
$$

它在常数向量方向的本征值为零，其正交补上的本征值为 $5/8$，因此秩为四。但五个向量全部属于实维数三的空间，Gram 秩必不超过三，矛盾。故所求普通核不存在。证毕。

这个反例并不与 (55.9) 矛盾，因为对于 $L=I_5$，固定二点条件律的精确集合权确实全为一。它表明当把原随机点数强行限制为一个整数时，虽然生成律仍可通过行列式权定义，未必能再用普通投影 DPP 的包含核表示。与此相反，若原核本就是某个秩固定投影，则点数本来确定，条件在这个点数事件上不会改变概率律。

**小结。** 任意有限 DPP 在逐位置严格正外场加权下封闭，新核可由一个始终可逆的正矩阵显式给出；统一外场则将本征值按 odds 比例调整，点数均值及方差由势函数导数控制。固定点数条件律有基本对称多项式归一化，却不一定仍有普通 Hermitian 包含核。通过具体秩反例，明确区分了两种概率模型。

## 习题

<div data-mb-exercise="ch55-ex01">

取原核 $K=\operatorname{diag}(1/3,2/3)$、外场 $D=\operatorname{diag}(2,3)$。由 (55.4) 求新核，并分别用独立 Bernoulli 概率外场加权直接核对两个新参数。

</div>

<div data-mb-exercise="ch55-ex02">

令 $K=uu^*$ 为秩一投影，$\|u\|=1$。用 (55.1) 求外场后唯一入选点的概率，并写一个对应的秩一投影核。

</div>

<div data-mb-exercise="ch55-ex03">

若原核谱为 $(1,1/2,0)$，统一外场 $t=3$ 时求新谱、点数期望与方差，并给原过程外场可匹配的平均点数范围。

</div>

<div data-mb-exercise="ch55-ex04">

设严格收缩核对应的 $L$-ensemble 矩阵 $L=\operatorname{diag}(1,2,3)$。在 $N=2$ 的条件下求三个二元素子集概率及归一化常数。

</div>

<div data-mb-exercise="ch55-ex05">

取五点上的独立同分布 Bernoulli$(1/2)$ 点过程，条件 $N=1$ 下求精确集合概率，并构造一个相应普通 DPP 核。该结论与命题55.2 是否矛盾？

</div>
