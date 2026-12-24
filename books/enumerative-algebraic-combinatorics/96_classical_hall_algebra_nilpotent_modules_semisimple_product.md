# 第九十六章　经典 Hall 代数：把幂零算子的子模计数变成乘法

分拆既描述杨图，也描述有限维幂零算子的 Jordan 块大小。若给定一个幂零算子及其保持的子空间，该子空间和商空间又各有一份分拆。数出这类子空间的个数，就能把两个分拆相乘，并利用双层不变子空间旗标证明乘法满足结合律。本章构造经典 Hall 代数，并对半单子模的乘法推导显式 Gaussian 二项式系数公式。

## 96.1 幂零模与分拆

固定有限域 $\mathbb F_q$，令 $A=\mathbb F_q[T]$。以下只考虑有限维 $\mathbb F_q$ 向量空间上由幂零算子 $T$ 给出的 $A$ 模。由 Jordan 标准形，每个此类模同构于唯一的
$$
 M_\lambda=\bigoplus_{j=1}^{\ell(\lambda)}
           \mathbb F_q[T]/(T^{\lambda_j}),
 \qquad \lambda_1\ge\cdots\ge\lambda_{\ell(\lambda)}>0.
$$
其维数为 $|\lambda|=\sum_j\lambda_j$，空分拆对应零模。用共轭分拆记号 $\lambda'_i=\#\{j:\lambda_j\ge i\}$，则
$$
 \dim\ker T^i=\sum_{h=1}^{i}\lambda'_h,\qquad
 \dim T^{i-1}M_\lambda-\dim T^iM_\lambda=\lambda'_i.
 \tag{96.1}
$$
两式直接对各 Jordan 块计算后相加。设 $m_i(\lambda)=\lambda'_i-\lambda'_{i+1}$ 为大小恰为 $i$ 的块数。

对三个分拆定义 Hall 数
$$
 F_{\mu,\nu}^{\lambda}(q)
 =\#\{U\subseteq M_\lambda:
 U\text{ 为 }A\text{ 子模},\ U\cong M_\nu,\ M_\lambda/U\cong M_\mu\}.
 \tag{96.2}
$$
第二指标 $\nu$ 是子模型，第一个指标 $\mu$ 是商型。被数的是具体子空间，不是同构类或嵌入映射；不能再事后乘自同构群的大小。

## 96.2 旗标数证明 Hall 乘法结合且交换

定义自由阿贝尔群 $\mathcal H_q=\bigoplus_\lambda\mathbb Z u_\lambda$ 及双线性乘法
$$
 u_\mu u_\nu=\sum_\lambda F_{\mu,\nu}^{\lambda}(q)u_\lambda.
 \tag{96.3}
$$
因为非零系数必须满足 $|\lambda|=|\mu|+|\nu|$，每个和有限；$u_\varnothing$ 是单位。要核对结合律，固定 $M_\lambda$，两种乘法顺序都计数子模旗标
$$
 0\subseteq U\subseteq V\subseteq M_\lambda,\qquad
 U\cong M_\gamma,\quad V/U\cong M_\nu,\quad M_\lambda/V\cong M_\mu .
$$
按先选 $U$、再在商 $M_\lambda/U$ 内选择 $V/U$ 的方式分组，数目为
$$
 \sum_\rho F_{\mu,\nu}^{\rho}(q)F_{\rho,\gamma}^{\lambda}(q),
$$
即 $(u_\mu u_\nu)u_\gamma$ 的系数。按先选 $V$ 后选 $U$，则为
$$
 \sum_\sigma F_{\nu,\gamma}^{\sigma}(q)F_{\mu,\sigma}^{\lambda}(q),
$$
即 $u_\mu(u_\nu u_\gamma)$ 的系数。两种合计数的是相同的有限旗标集合，故结合律成立。

此外，对 $M$ 取向量空间对偶，并令 $T$ 在对偶上作用为 $(T^*\phi)(v)=\phi(Tv)$。每个幂零 Jordan 块的转置与它相似（反转 Jordan 基顺序），故 $M_\lambda^*\cong M_\lambda$。对给定子模 $U\subseteq M$，取湮灭子
$$
 U^\perp=\{\phi\in M^*:\phi|_U=0\}.
$$
它是 $T^*$-稳定空间，与 $(M/U)^*$ 同构，而 $M^*/U^\perp\cong U^*$（限制到 $U$ 的映射满射）。取湮灭子是反向可逆操作，选择一个固定同构 $M_\lambda^*\cong M_\lambda$ 后，得到交换子模与商型的双射。因此 $F_{\mu,\nu}^\lambda=F_{\nu,\mu}^\lambda$，Hall 乘法交换。这里交换性针对单个幂零算子的模范畴，不能推广到任意子模计数代数。

## 96.3 半单子模的类型由 socle 旗标决定

令 $V=M_\lambda$，考虑 $\nu=(1^r)$，即要数 $T$ 在 $U$ 上为零、维数 $r$ 的子模。等价于选 $r$ 维子空间 $U\subseteq\ker T$，并控制 $V/U$ 的 Jordan 型。

在 $\ker T$ 中定义递降旗标
$$
 F_i=\ker T\cap T^{i-1}V\quad(i\ge1).
$$
每个大小为 $l$ 的 Jordan 块贡献一个末端基向量给 $F_i$ 当且仅当 $l\ge i$，故 $\dim F_i=\lambda'_i$，特别地 $\dim F_i/F_{i+1}=m_i(\lambda)$。令
$$
 s_i=\dim(U\cap F_i),\qquad r_i=s_i-s_{i+1}.
 \tag{96.4}
$$
则 $\sum_i r_i=r$，$0\le r_i\le m_i(\lambda)$，后一个不等式来自 $U\cap F_i$ 映至 $F_i/F_{i+1}$ 的像维数。另一方面令商型为 $\mu$。商上的像为
$$
 T^j(V/U)=(T^jV+U)/U,\qquad
 \dim T^j(V/U)=\dim T^jV-s_{j+1},
$$
因为 $U\subseteq\ker T$。对相邻 $j$ 取差并用 (96.1)，得
$$
 \boxed{\mu'_i=\lambda'_i-r_i.}
 \tag{96.5}
$$
因此给定商型后每个 $r_i$ 被唯一确定。相应的行杨图描述是从 $\lambda$ 中删除一个竖条（每一行至多去一个格，且结果仍为分拆）：在原长度恰为 $i$ 的 $m_i(\lambda)$ 行中，$r_i$ 行被缩短一格。条件 $r_i\le m_i(\lambda)$ 与 $\sum_i r_i=r$ 正是这一描述所需的条件。

$U$ 不一定由若干单独 Jordan 块的末端向量张成，也可混合不同长短的块。式 (96.5) 说明商型依赖于旗标交维数，而不是某次随意选择 Jordan 基上的非零系数个数。

## 96.4 逐层选择子空间的计数

记 $\displaystyle {m\brack r}_q$ 为 $\mathbb F_q^m$ 中 $r$ 维子空间数：
$$
 {m\brack r}_q=\prod_{j=0}^{r-1}\frac{q^{m-j}-1}{q^{r-j}-1}
 \quad(0\le r\le m).
$$
当 $r=0$ 时为空积一。公式来自数 $r$ 个有序线性无关向量，再除以每个 $r$ 维空间的有序基数。

为了计算 (96.2)，从旗标最深处开始，假设 $U_{i+1}=U\cap F_{i+1}$ 已选完。要选 $U_i=U\cap F_i$，要求 $U_i\cap F_{i+1}=U_{i+1}$，且其在 $F_i/F_{i+1}$ 的像 $L_i$ 维数 $r_i$。首先为 $L_i$ 有 $\displaystyle {m_i(\lambda)\brack r_i}_q$ 种选择。固定一个线性截面将其提升到 $F_i/U_{i+1}$ 后，所有符合条件的 $U_i/U_{i+1}$ 都恰为某个线性映射
$$
 L_i\longrightarrow F_{i+1}/U_{i+1}
$$
的图。理由是该子空间投影到 $L_i$ 为线性同构；每个投影原像的深层分量恰选定该映射。反过来任一图都满足要求的交集和像。因此固定 $L_i$ 后恰有 $q^{r_i(\lambda'_{i+1}-s_{i+1})}$ 种选择，且对每个已有的 $U_{i+1}$ 数目相同。

逐层相乘并使用 $U_1=U$，由 (96.4)–(96.5) 得主公式。

**定理（半单 Hall 乘法）。** 若 $r_i=\lambda'_i-\mu'_i$ 满足 $0\le r_i\le m_i(\lambda)$ 且 $\sum_i r_i=r$，则
$$
 \boxed{F_{\mu,(1^r)}^\lambda(q)
 =q^{\sum_i r_i(\lambda'_{i+1}-s_{i+1})}
       \prod_i{m_i(\lambda)\brack r_i}_q,\qquad
 s_i=\sum_{j\ge i}r_j.}
 \tag{96.6}
$$
若不满足这些条件，系数为零。逐层图空间构造也证明满足条件时确实存在子模，并非只证明必要条件。竖条限制与具体数值均被同一旗标数读出。

## 96.5 小块例子及半单自身乘法

例如 $\lambda=(2,1)$ 时 $\lambda'=(2,1)$，$m_1=m_2=1$。若 $r=1$，有两种情况：

- $r_1=1,r_2=0$，则 $\mu'=(1,1)$、$\mu=(2)$，公式给出 $q$ 个子模；
- $r_1=0,r_2=1$，则 $\mu'=(2,0)$、$\mu=(1,1)$，公式给出一个子模。

这可直接在二维 $\ker T$ 中检验：它有 $q+1$ 条直线，其中只有 $TV$ 是深层旗标 $F_2$ 中的直线，商为半单；其他 $q$ 条直线使商仍有长度二的块。

若 $\lambda=(1^{a+b})$ 本身半单，任意 $b$ 维子空间的商都为 $(1^a)$，故
$$
 F_{(1^a),(1^b)}^{(1^{a+b})}(q)={a+b\brack b}_q .
$$
但在 $u_{(1^a)}u_{(1^b)}$ 中，还可能有非半单的 $\lambda$，这正是扩张带来的额外项。例如两个一维半单的乘积为
$$
 u_{(1)}^2=u_{(2)}+(q+1)u_{(1,1)}.
$$
长度二的单块中只有一个一维不变子空间，而二维零算子中每条直线都可作为子模。不能因为两个输入都半单就把扩张也判定为半单。

## 习题

<div data-mb-exercise="ch96-ex01">

在 $M_{(2,1)}$ 上取 Jordan 基 $a,b,c$，使 $Ta=b,Tb=Tc=0$。直接逐条描述一维不变子空间，根据商算子的秩区分商型，并核对 96.5 的计数。

</div>

<div data-mb-exercise="ch96-ex02">

设 $\lambda=(3,2,2,1)$，$\mu=(3,2,1)$。计算 $F_{\mu,(1^2)}^\lambda(q)$ 的各个旗标参数及最终值。

</div>

<div data-mb-exercise="ch96-ex03">

计算 $F_{(2),(1^2)}^{(3,1)}(q)$ 与 $F_{(1,1),(1^2)}^{(3,1)}(q)$，说明为什么两个结果不同。再判断 $F_{(2),(1^2)}^{(2,2)}(q)$ 是否为零。

</div>

<div data-mb-exercise="ch96-ex04">

写出 $u_{(1^2)}u_{(1)}$ 的全部项及系数。可用 Hall 乘法交换性，将一维半单选择放在第二指标。

</div>

<div data-mb-exercise="ch96-ex05">

利用结合律的旗标解释计算 $u_{(1)}^3$ 中 $u_{(3)},u_{(2,1)},u_{(1,1,1)}$ 的系数，并用 $u_{(1)}^2$ 的表达核对。

</div>
