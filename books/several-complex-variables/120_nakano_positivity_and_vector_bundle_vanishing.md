# 第一百二十章　Nakano 正性与向量丛的消失定理

对于线丛，曲率不仅是一个 $(1,1)$ 形式，而且在纤维中只起标量乘法的作用，所以判断它是否为正只需要考察底空间的方向。但在高秩向量丛中，曲率是自同态值形式，会同时耦合底空间方向与纤维方向。要从 Bochner–Kodaira–Nakano 恒等式推出消失定理，必须知道这种耦合究竟控制了哪一个张量空间。本章引入 Griffiths 和 Nakano 两种正性，并精确把后者连接到 $(n,q)$ 形式的曲率项，得到向量丛版的消失估计。

## 120.1　可分解方向与一般张量方向

设 $E$ 为复流形上的全纯向量丛，赋予 Hermitian 度量及第六十一章定义的 Chern 联络，曲率记为 $\Theta_E$。固定底空间一点，取相对于 Kähler 度量的单位复余切基和纤维的单位 Hermitian 基，在该点写
$$
                      i\Theta_E=i\sum_{i,j}
                                          dz_i\wedge d\bar z_j\,R_{i\bar j},
$$
其中 $R_{i\bar j}$ 为作用在纤维上的矩阵，自伴相容关系是 $R_{i\bar j}^*=R_{j\bar i}$。这是 Hermitian 联络的曲率性质，也可在点上选正规全纯框架，用 $R_{i\bar j}=-\partial_i\partial_{\bar j}H$ 验证。以下纤维内积约定第一变量线性。

对于 $n$ 个纤维向量 $u_1,\ldots,u_n$，考虑 Hermitian 二次型
$$
                       Q(u)=\sum_{i,j}
                                    \langle R_{i\bar j}u_i,u_j\rangle .
\tag{120.1}
$$
它为实数，并可看作 $T^{1,0}X\otimes E$ 上的 Hermitian 二次型。

- **Nakano 正性**：$Q(u)>0$ 对任意非零张量 $(u_i)$ 成立。
- **Griffiths 正性**：只要求 $Q(u)>0$ 对任意非零可分解张量 $u_i=v_i w$ 成立（$v\in\mathbb C^n$、$w\in E$ 均非零）。

两个条件与单位基的选择无关，因为它们只是同一个曲率张量在相应张量空间上的收缩。半正性则把严格正替换为非负。Nakano 正性立即蕴含 Griffiths 正性，反之一般不成立（下一章会给出明确反例）。若 $E$ 为线丛，任意 $(u_i)$ 都是可分解的（纤维只有一维），故两个条件等价，均为上一章的普通正曲率。

## 120.2　一般向量丛的曲率算子

对高秩 Hermitian 全纯向量丛，带丛的 Kähler 恒等式和 (118.3) 仍成立。为验证第一点，可以在任一点选 Kähler 正规坐标和全纯纤维框架，使 Hermitian 矩阵 $H$ 在该点为 $I$ 且全部一阶导数为零：先用常可逆矩阵令 $H=I$，再用全纯框架变化 $G(z)$（$G(0)=I$，$\partial_iG(0)=-\partial_i H(0)$）抵消每一个 $(1,0)$ 一阶导；Hermitian 性也使其余一阶导消失。故所有 Chern 联络与纤维内积的一阶附加项在该点消失，与线丛时证明完全相同。曲率的 $(1,1)$ 型使 (118.1) 对一般 $E$ 仍成立，于是 (118.3) 的算子展开给
$$
                 \Delta_{D''}-\Delta_{D'}
                                =[i\Theta_E\wedge(\cdot),\Lambda].
\tag{120.2}
$$

为计算这个曲率项，记 $E_i,\bar E_i$ 为标准 $(1,0),(0,1)$ 楔乘算子，$I_i,\bar I_i$ 为各自伴随。由 (65.2) 的交换子及反交换关系，
$$
 \begin{aligned}
          [iE_i\bar E_j,\Lambda]
                &= E_i I_j-\bar I_i\bar E_j\\
                &= E_i I_j+\bar E_j\bar I_i-\delta_{ij}.
 \end{aligned}
$$
在 $(n,q)$ 型上，全部 $n$ 个全纯基因子都已出现，因此 $E_i I_j=\delta_{ij}$：当 $i=j$ 时删去再补回不改原式，当 $i\ne j$ 时补上已经存在的 $i$ 因子给零。故在这一类型上，
$$
            [i\Theta_E\wedge,\Lambda]u
                       =\sum_{i,j}R_{i\bar j}\bar E_j\bar I_i u .
\tag{120.3}
$$
纤维上的矩阵 $R_{i\bar j}$ 与纯形式算子 $\bar E_j,\bar I_i$ 交换，且 $\bar E_j$ 的伴随就是 $\bar I_j$。因此
$$
 \left\langle[i\Theta_E\wedge,\Lambda]u,u\right\rangle
                   =\sum_{i,j}\langle R_{i\bar j}\bar I_i u,\bar I_j u\rangle .
\tag{120.4}
$$
展开为共同的正交 $(n,q-1)$ 外代数基，每一个基元素前面的纤维系数形成 $n$ 个向量，而上述式子就是对每个这样的系数张量施加 (120.1)，再求和。这精确解释了这里需要对**一般**张量成立的 Nakano 条件，而不是只对可分解张量的 Griffiths 条件。

## 120.3　Nakano 消失估计

设 $X$ 紧 Kähler，$E$ Nakano 正。因曲率与度量光滑、单位张量球面在紧底空间上组成紧束，存在常数 $\mu>0$ 使
$$
                         Q(u)\ge\mu\sum_i\|u_i\|^2 .
$$
于是 (120.4) 的右边至少为 $\mu\sum_i\|\bar I_i u\|^2$。在反全纯次数 $q$ 的外代数基上，每个基形式恰有 $q$ 个反全纯坐标因子，删去每个存在因子都保持其范数，因此 $\sum_i\|\bar I_i u\|^2=q\|u\|^2$。结合 (120.2) 并在紧流形上积分，得到
$$
                   \|D''u\|^2+\|(D'')^*u\|^2
                              \ge q\mu\|u\|^2
                     \quad\text{对所有光滑 } E\text{-值 }(n,q)\text{ 形式}.
\tag{120.5}
$$
所以对于 $q>0$，调和代表只能为零。应用上一章使用的同一 Dolbeault 及椭圆 Hodge 定理输入，得到 **Nakano 消失定理**：
$$
                              H^q(X,K_X\otimes E)=0\quad(q>0)
\tag{120.6}
$$
对任意满足上述正性假设的全纯向量丛成立。该论证同时解释了为何线丛中可以用底方向上的正曲率，而高秩时必须考虑纤维与底方向的耦合。

## 习题

<div data-mb-exercise="ch120-ex01">

**练习 120.1。** 证明秩一线丛的 Nakano 正性、Griffiths 正性和普通曲率正性三者等价。

</div>

<div data-mb-exercise="ch120-ex02">

**练习 120.2。** 在 $(n,q)$ 外代数空间上，证明 $\sum_i\|\bar I_i u\|^2=q\|u\|^2$。需说明为何不同的基形式在固定一次收缩后仍不会产生非正交的交叉项。

</div>

<div data-mb-exercise="ch120-ex03">

**练习 120.3。** 若一个向量丛曲率在某点具有 $R_{i\bar j}=\lambda_i\delta_{ij}I_E$ 的形式，试计算其 Nakano 二次型以及 $(n,q)$ 类型的曲率算子，核对与第118章线丛模型的一致性。

</div>

<div data-mb-exercise="ch120-ex04">

**练习 120.4。** 设 $E_1,E_2$ 为 Nakano 正向量丛，各赋给定 Hermitian 度量。证明直和丛 $E_1\oplus E_2$ 在直和度量下仍 Nakano 正，并利用 (120.6) 得到相应消失。

</div>

<div data-mb-exercise="ch120-ex05">

**练习 120.5。** 设 $E$ 至少 Nakano 半正，$L$ 为严格正线丛。证明张量积 $E\otimes L$ 在张量度量下 Nakano 正，并写出从 (120.6) 得到的上同调消失。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十章)
