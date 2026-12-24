# 第九十九章　双旗标质量与 Hall–Littlewood 正交性：相交矩阵上的幂零因子

第三十六章在幂和基上给出变形 Hall 内积；第九十七章通过 Hall 代数构造了归一化对称函数基。为了将两个构造连接起来，本章对同一个幂零算子的两份不变旗标做加权计数。两份旗标的相对位置用一个非负整数矩阵记录，其稳定子及保持两旗标的幂零算子具有共同的块三角结构。经过质量归一化，每个交格独立贡献上一章的生成函数，最终恢复幂和内积，并证明 Hall–Littlewood 基的正交范数。

## 99.1 由模自同构群得到一个配对

在 $\mathcal H_q\otimes\mathbb Q$ 的每个次数上定义双线性型
$$
 (u_\lambda,u_\mu)_q=\delta_{\lambda,\mu}\frac1{a_\lambda(q)}.
 \tag{99.1}
$$
令 $\Phi$ 为第九十七章的同构，在 $\Lambda_\mathbb Q$ 上定义归一化配对 $\langle\ ,\ \rangle_*$：次数不同的两元素配对为零；若二者都为次数 $n$，
$$
 \langle\Phi(f),\Phi(g)\rangle_*=q^n(f,g)_q.
 \tag{99.2}
$$
直接由 (97.6)、(98.3) 已知归一化基正交，且
$$
 \langle P_\lambda^{\mathrm H},P_\lambda^{\mathrm H}\rangle_*
 =\frac{q^{|\lambda|+2n(\lambda)}}{a_\lambda(q)}
 =\frac1{b_\lambda^{\mathrm{HL}}(t)}.
 \tag{99.3}
$$
但尚未证明此配对就是第三十六章的变形 Hall 内积。为此必须明确它在幂和基或另一组已知基上的值，不能仅凭两者都称为 Hall 配对而认定一致。

令 $A_d=\sum_{|\lambda|=d}u_\lambda$（$A_0=1$）。由 (97.10)，$\Phi(A_d)=h_d$。对非负整数序列 $\alpha=(\alpha_1,\ldots,\alpha_l)$、$\sum_i\alpha_i=n$，定义 $A_\alpha=A_{\alpha_l}\cdots A_{\alpha_1}$。它的 $u_\lambda$ 系数恰为 $M_\lambda$ 中 $T$-不变旗标 $0=U_0\subseteq U_1\subseteq\cdots\subseteq U_l=M_\lambda$ 的数量，增量维数为 $\alpha_i$，不再规定各商的 Jordan 型。允许增量为零，即连续子空间可相同。记这个数为 $f_\alpha(T)$。

在同一 $n$ 维空间取另一序列 $\beta=(\beta_1,\ldots,\beta_m)$。则 (99.1) 给
$$
 (A_\alpha,A_\beta)_q
 =\frac1{|\operatorname{GL}_n|}\!
 \sum_{\substack{T\in\operatorname{Mat}_n(\mathbb F_q)\\T\text{ 幂零}}}
 f_\alpha(T)f_\beta(T).
 \tag{99.4}
$$
这里用共轭轨道大小 $|\operatorname{GL}_n|/a_\lambda(q)$ 将按模型求和替换为对矩阵求和。因此它数的是三元组 $(T,U_\bullet,V_\bullet)$ 的数量除以 $|\operatorname{GL}_n|$，其中 $T$ 幂零并同时保持两份指定增量类型的旗标。

## 99.2 两份旗标的相对位置矩阵

固定两份普通线性旗标 $U_\bullet,V_\bullet$，定义
$$
 W_{ij}=U_i\cap V_j,\qquad
 m_{ij}=\dim W_{ij}-\dim W_{i-1,j}-\dim W_{i,j-1}
                      +\dim W_{i-1,j-1}.
 \tag{99.5}
$$
边界 $W_{0,j},W_{i,0}$ 为零。由于 $W_{i-1,j}\cap W_{i,j-1}=W_{i-1,j-1}$，$m_{ij}$ 恰是商空间
$$
 W_{ij}/(W_{i-1,j}+W_{i,j-1})
$$
的维数，故非负。对固定 $i$ 逐 $j$ 求和消去，得行和 $\alpha_i$；对固定 $j$ 逐 $i$ 求和，得列和 $\beta_j$。

逐个按 $i+j$ 增大的顺序，选 $E_{ij}$ 为 $W_{i-1,j}+W_{i,j-1}$ 在 $W_{ij}$ 中的线性补空间。由归纳可得
$$
 W_{ij}=\bigoplus_{a\le i,\ b\le j} E_{ab},\qquad
 \dim E_{ij}=m_{ij}.
 \tag{99.6}
$$
归纳中两前驱矩形的块并的确是直接和：它们的交恰是已知公共矩形的直和，所以合并后重叠只需删去这些重复块；再加入补空间 $E_{ij}$ 即得较大矩形。特别地整个空间分为全部 $E_{ij}$ 的直和，两个旗标分别由行前缀和列前缀给出。

因此 $\operatorname{GL}_n$ 在给定的两份旗标类型上的对角作用，其轨道恰由非负整数矩阵 $(m_{ij})$ 分类，行、列和为 $\alpha,\beta$。确实，若矩阵相同，选每个 $E_{ij}$ 的基并逐块匹配，即得同时保持两份旗标的线性同构。反过来同构保持所有交维数。任意满足边际和的非负矩阵都可以先构造对应直和，再以行列前缀构造旗标，故每个矩阵都真正出现。

## 99.3 公共稳定子与保持旗标的幂零算子

在分解 (99.6) 下，保持两份旗标的线性算子 $L$ 恰满足
$$
 L(E_{ij})\subseteq\bigoplus_{a\le i,\ b\le j}E_{ab}.
 \tag{99.7}
$$
因为保持两旗标意味着 $L(W_{ij})\subseteq W_{ij}$；每个块的这一条件既必要也充分。按任何兼容偏序 $(a,b)\le(i,j)$ 的全序排列非零块，例如先排 $i+j$，再任意打破并列，可以将这些算子的矩阵视作块上三角矩阵。对角矩阵为每个 $E_{ij}$ 的任意端同态，允许的非对角块是由 (99.7) 给出的线性空间。设其总维数为 $D_M$（其具体数值不必计算）。

一个这样的 $L$ 可逆当且仅当各对角块均可逆。这来自块三角矩阵的行列式；若 $L$ 可逆且保持旗标，各旗标子空间被单射映到自身，维数相同即满射，所以逆也保持它们。于是双旗标在 $\operatorname{GL}_n$ 上的稳定子大小为
$$
 |\operatorname{Stab}(M)|=q^{D_M}\prod_{ij}|\operatorname{GL}_{m_{ij}}|.
 \tag{99.8}
$$
另一方面 $L$ 幂零当且仅当所有对角块幂零：必要性由对角块取商得到；充分性可用块上三角矩阵的特征多项式为对角块特征多项式之积，因而它等于 $X^n$，由 Cayley–Hamilton 定理得 $L^n=0$。所以保持两旗标的全部幂零算子数为
$$
 q^{D_M}\prod_{ij} N_{m_{ij}}(q).
 \tag{99.9}
$$
除以稳定子，允许非对角块的幂 $q^{D_M}$ 恰好约去。这一步是交格质量独立相乘的真正原因，而不是假定各块算子的 Jordan 型独立。

## 99.4 双旗标质量的精确求和

按 (99.5) 的矩阵对式 (99.4) 分组。每个位置矩阵对应一个双旗标轨道，大小为 $|\operatorname{GL}_n|/|\operatorname{Stab}(M)|$；该轨道上保持旗标的幂零矩阵数相同，所以该轨道归一化贡献为 (99.9) 除以 (99.8)。由 (98.5) 及归一化 (99.2)，得到
$$
 \begin{aligned}
 \langle h_\alpha,h_\beta\rangle_*
 &=q^n\sum_{\substack{M=(m_{ij})\ge0\\
                   \text{行和 }\alpha,\ \text{列和 }\beta}}
        \prod_{ij}\frac{N_{m_{ij}}(q)}
                          {|\operatorname{GL}_{m_{ij}}|}\\
 &=\sum_{\substack{M\ge0\\
             \text{行和 }\alpha,\ \text{列和 }\beta}}
        \prod_{ij}\frac1{(t;t)_{m_{ij}}}.
 \end{aligned}
 \tag{99.10}
$$
第二行使用 $N_k/|\operatorname{GL}_k|=t^k/(t;t)_k$，交格总和为 $n$，故与外部因子 $q^n$ 抵消。这一求和包含全部相对位置矩阵，每个矩阵只取一次，不能再额外乘排列相对位置数。

取所有可能边际和的生成函数，令 $X=(x_1,\ldots,x_l)$、$Y=(y_1,\ldots,y_m)$，两个有限变量列。用 (98.9) 的形式幂级数恒等式，得到
$$
 \begin{aligned}
 \sum_{\alpha,\beta}\langle h_\alpha,h_\beta\rangle_*x^\alpha y^\beta
 &=\prod_{i,j}\left(\sum_{d\ge0}\frac{(x_i y_j)^d}{(t;t)_d}\right)\\
 &=\prod_{i,j,k\ge0}(1-t^k x_i y_j)^{-1}\\
 &=\exp\left(\sum_{r\ge1}\frac{p_r(X)p_r(Y)}{r(1-t^r)}\right).
 \end{aligned}
 \tag{99.11}
$$
第二行的 $i,j$ 分别遍历两个有限变量列，$k\ge0$。对于固定 $t=q^{-1}\in(0,1)$，每个正次数的非平凡系数和收敛，展开指数、对数可逐次进行。

## 99.5 与幂和内积比较及正交性

引入另一组对称函数变量 $Z$，完全对称函数生成式满足
$$
 \sum_\alpha h_\alpha(Z)x^\alpha
 =\prod_{i,a}(1-x_i z_a)^{-1}
 =\sum_\lambda\frac{p_\lambda(X)p_\lambda(Z)}{z_\lambda}.
$$
对两份该生成式的 $Z$ 变量作配对，左侧恰给 (99.11) 最左部分。右侧按幂和基展开，得到
$$
 \sum_{\lambda,\mu}
 \frac{\langle p_\lambda,p_\mu\rangle_*}{z_\lambda z_\mu}
 p_\lambda(X)p_\mu(Y).
$$
而 (99.11) 末项的指数展开为
$$
 \sum_\lambda
 \frac{p_\lambda(X)p_\lambda(Y)}
      {z_\lambda\prod_j(1-t^{\lambda_j})}.
$$
固定总次数，取足够多变量，比较独立的幂和基系数即可推出
$$
 \boxed{\langle p_\lambda,p_\mu\rangle_*
 =\delta_{\lambda,\mu}\frac{z_\lambda}{\prod_j(1-t^{\lambda_j})}.}
 \tag{99.12}
$$
这正是第三十六章的变形 Hall 内积。因此归一化的 Hall 基在该内积下正交，范数由 (99.3) 给出。由于 $P_\lambda^{\mathrm H}$ 可以按 (97.8) 在形式参数 $t$ 上定义，其系数是多项式，而内积系数为有理函数，(99.12) 和 (99.3) 在所有 $t=q^{-1}$ 的无穷多个值上成立，故相应内积结论也作为有理函数恒等式成立，不必只限于有限域参数。

为简记，令
$$
 Q_\lambda=b_\lambda^{\mathrm{HL}}(t)P_\lambda^{\mathrm H}.
$$
于是 $\langle P_\lambda^{\mathrm H},Q_\mu\rangle_t=\delta_{\lambda,\mu}$，两个基互为对偶。按照第三十六章的再生核结论，其对偶基展开为
$$
 \boxed{\sum_\lambda P_\lambda^{\mathrm H}(X;t)Q_\lambda(Y;t)
 =\exp\left(\sum_{r\ge1}\frac{1-t^r}{r}p_r(X)p_r(Y)\right)
 =\prod_{i,j}\frac{1-tx_i y_j}{1-x_i y_j}.}
 \tag{99.13}
$$
不要将 (99.11) 和 (99.13) 的两个指数权重混淆：前者来自对普通完全对称函数生成式直接配对，包含 $1/(1-t^r)$；后者来自对偶基组成的再生核，包含内积的逆权重 $1-t^r$。这两种权重相反，恰使配对与再生核彼此吻合。

## 习题

<div data-mb-exercise="ch99-ex01">

在 $n=2$、$\alpha=\beta=(1,1)$ 的情形，列出全部相交矩阵，计算 $\langle h_1^2,h_1^2\rangle_*$，再用 (99.12) 核对。

</div>

<div data-mb-exercise="ch99-ex02">

取 $\alpha=(2),\beta=(1,1)$，求 $\langle h_2,h_1^2\rangle_*$；同样计算 $\langle h_2,h_2\rangle_*$。利用 $h_2=(p_1^2+p_2)/2$ 独立核对。

</div>

<div data-mb-exercise="ch99-ex03">

设双旗标相交矩阵为 $\begin{pmatrix}1&1\\1&0\end{pmatrix}$。写出非零块之间允许的非对角方向，计算稳定子群大小与保持两旗标的幂零算子数，再求其比值。

</div>

<div data-mb-exercise="ch99-ex04">

由 (99.3) 求 $P_{(2,1)}^{\mathrm H}$ 与 $P_{(1,1,1)}^{\mathrm H}$ 的平方范数及二者配对。说明为什么仅依据二者处于同一次数还不能推出正交。

</div>

<div data-mb-exercise="ch99-ex05">

取 $\alpha=(2,1),\beta=(1,2)$，列出满足边际和的全部二乘二非负整数矩阵，计算 $\langle h_2h_1,h_1h_2\rangle_*$；再用幂和展开核对。

</div>
