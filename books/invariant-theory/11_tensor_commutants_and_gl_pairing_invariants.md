# 第十一章　张量双交换子与一般线性群的配对不变量

上一章在行列足够独立时，可以先规范化一组向量，再直接读出不变量。若向量和协向量都比空间维数多，这一步就不够了；所幸可以换一个入口，把多项式拆成每份输入都只出现一次的多线性式。对这样的输入，所有不变量仍然只是重新配对。证明的决定步骤，是看清哪些线性算子同时与所有张量幂换基交换，然后把它们还原成交换张量因子的操作。

## 11.1　张量幂的交换子

设 $V=\mathbb C^n$，$T_d=V^{\otimes d}$，$d\ge1$。让 $P_\sigma$（$\sigma\in S_d$）按 $\sigma$ 置换张量因子；约定 $P_\sigma(v_1\otimes\cdots\otimes v_d)=v_{\sigma^{-1}(1)}\otimes\cdots\otimes v_{\sigma^{-1}(d)}$。对一组算子 $\mathcal A$，记 $\mathcal A'$ 为与它们逐一交换的算子构成的代数。令 $\mathcal B=\operatorname{span}_{\mathbb C}\{P_\sigma\}$，这是含幺代数，在张量积内积下也对取伴随封闭。

**引理 11.1（有限维双交换子）。** 若有限维复内积空间 $T$ 上的含幺子代数 $\mathcal A\subseteq\operatorname{End}(T)$ 对取伴随封闭，则 $\mathcal A''=\mathcal A$。

**证明。** 一边 $\mathcal A\subseteq\mathcal A''$ 由定义成立。取 $R\in\mathcal A''$ 和 $T$ 的基 $e_1,\ldots,e_m$，在 $T^{\oplus m}$ 中考察子空间
$$
L=\{(Ae_1,\ldots,Ae_m):A\in\mathcal A\}.
$$
它在每个对角算子 $\operatorname{diag}(A,\ldots,A)$ 下不变。也在该算子的伴随下不变，故 $L^\perp$ 同样不变。于是到 $L$ 的正交投影 $Q$ 与每个这样的对角算子交换，其各矩阵分块 $Q_{ij}$ 都在 $\mathcal A'$。由 $R$ 与 $Q_{ij}$ 逐一交换，$\operatorname{diag}(R,\ldots,R)$ 与 $Q$ 交换，所以保持 $L$。因为 $(e_1,\ldots,e_m)\in L$，存在 $A\in\mathcal A$ 使 $Re_i=Ae_i$ 对每个 $i$ 成立，故 $R=A$。$\square$

**定理 11.2（张量幂换基的交换子）。** 与所有 $g^{\otimes d}$（$g\in GL(V)$）交换的算子，恰由复线性组合的 $P_\sigma$ 给出。

**证明。** 用初等矩阵基可验证 $\operatorname{End}(T_d)=\operatorname{End}(V)^{\otimes d}$。在后者中，以 $P_\sigma$ 作共轭就是置换张量因子，所以 $\mathcal B'$ 是对这些置换不变的张量空间。在任一单项纯张量上取所有置换之和，所得张量张成这一空间，因为对有限群取平均是到不变子空间的投影。又对任意 $X_1,\ldots,X_d\in\operatorname{End}(V)$，有
$$
\sum_{J\subseteq\{1,\ldots,d\}}(-1)^{d-|J|}
\left(\sum_{j\in J}X_j\right)^{\otimes d}
=\sum_{\sigma\in S_d}X_{\sigma(1)}\otimes\cdots\otimes X_{\sigma(d)}.
$$
展开左侧，缺某个下标的词被交替求和消去；剩下的词每个下标恰出现一次。于是 $\mathcal B'$ 由全部 $X^{\otimes d}$ 线性张成。固定任意 $X$，选 $d+1$ 个不同复数 $t$ 使 $X+tI$ 可逆。张量值多项式 $(X+tI)^{\otimes d}$ 的次数为至多 $d$，插值可从这些可逆样本写出它在 $t=0$ 的值 $X^{\otimes d}$。因此 $\mathcal B'$ 也由可逆 $g$ 的 $g^{\otimes d}$ 张成。其交换子是 $\mathcal B''=\mathcal B$，即所求。$\square$

## 11.2　把多项式极化成配对

设 $v_1,\ldots,v_d\in V$，$\lambda_1,\ldots,\lambda_d\in V^*$。任一关于这 $2d$ 份输入的多线性标量函数唯一写成
$$
(\lambda_1\otimes\cdots\otimes\lambda_d)
\bigl(R(v_1\otimes\cdots\otimes v_d)\bigr)
$$
对某个 $R\in\operatorname{End}(T_d)$ 成立。这是张量积的泛性质与张量积对偶配对非退化的结果，也可对基向量逐项确定 $R$ 的矩阵。对 $v_i\mapsto gv_i$、$\lambda_i\mapsto\lambda_i\circ g^{-1}$ 不变，恰要求 $(g^{-1})^{\otimes d}R g^{\otimes d}=R$。由定理 11.2，这些函数由 $\prod_i\lambda_i(v_{\sigma(i)})$ 张成；把置换取逆不改变这一族。

**定理 11.3（一般线性群的配对生成定理）。** 对上一章中任意 $p,n,q$，$\mathbb C[\mathcal X]^{GL(V)}$ 都由 $C_{ij}=(BA)_{ij}$ 生成。

**证明。** 把不变多项式分成对每个向量变量和每个协向量变量各自齐次的部分。因为作用在线性地改变每一份输入，而不混合不同输入，这些部分各自不变。数乘 $g=tI$ 要求每个非零部分的向量总次数等于协向量总次数，记二者为 $d$。$d=0$ 时只是常数。

极化一个这样的部分：把某个次数为 $b$ 的向量变量替换为 $t_1v_1+\cdots+t_bv_b$，取 $t_1\cdots t_b$ 的系数；对每份输入都这样做。所得函数对各新输入多线性，而且不变，因为替换与 $g$ 的作用交换。把同一输入产生的各份变量重新设成相同，系数变成原多项式乘各个 $b!$ 的积，这个数在 $\mathbb C$ 中可逆。多线性式已由各份向量与协向量的配对乘积张成，重新合并后便得到原来的 $C_{ij}$ 的多项式。反向每个配对显然不变，得所求。$\square$

## 11.3　什么时候只有一个行列式关系

由命题 10.1，所有配对矩阵形成秩至多 $n$ 的点集。设 $I_{n+1}$ 是抽象 $q\times p$ 矩阵的所有 $(n+1)$ 阶子式生成的理想（若不存在这类子式，则取零理想）。由复域零点定理，代入 $C=BA$ 的核是 $\sqrt{I_{n+1}}$，从而不变量环等于这一秩点集的坐标环。这个论证只从点集辨认根理想，不直接断言任意尺寸下 $I_{n+1}$ 自身是根理想。

不过若 $p=q=n+1$，确有
$$
\mathbb C[\mathcal X]^{GL(V)}
\cong\mathbb C[X_{ij}]/(\det X),\qquad X_{ij}\longmapsto (BA)_{ij}.
\tag{11.1}
$$
因为秩至多 $n$ 的点集是仿射空间 $\mathcal X$ 的多项式像，故不可约；它又恰是 $\det C=0$ 的点集。由唯一分解和零点定理，不可约零点集迫使 $\det C$ 是某个不可约多项式的幂乘一个非零常数。取 $C=\operatorname{diag}(1,\ldots,1,0)$，对末个对角变量的偏导为 $1$，故该幂次数只能为一。于是主理想 $(\det C)$ 本身已是根理想，得到 (11.1)。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 在 $d=2$ 时，直接用三个平方张量表达 $X\otimes Y+Y\otimes X$，并说明为何允许把平方张量的底数限制为可逆矩阵。再判断 $n=2$ 时恒等与交换两因子的算子是否线性独立。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 对两个向量、两个协向量，多线性配对的两个单项式是哪两个？将配对形成的二阶行列式写成它们之差，并说明 $n=1$ 时这个差为何必为零。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 取 $n=2,p=q=3$。用式 (11.1) 求原始矩阵项总次数四和六的不变量空间维数，并说明为何在次数六恰少一个维度。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 取 $p=q=2$，要求不变量在两向量上的次数为 $(2,1)$，在两协向量上的次数为 $(1,2)$。分别求 $n\ge2$ 和 $n=1$ 时该分量的维数与一组基。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 若 $n\ge d$，证明 $d$ 个向量与 $d$ 个协向量的多线性不变量空间维数为 $d!$。要求用一条具体张量来证明所有置换算子线性独立。

</div>
