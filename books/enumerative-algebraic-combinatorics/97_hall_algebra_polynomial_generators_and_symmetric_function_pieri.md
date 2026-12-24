# 第九十七章　Hall 代数的多项式生成元与对称函数：旗标三角性和变形 Pieri 系数

上一章的 Hall 乘法为每对分拆分配了子模计数。表面上它似乎需要将所有分拆都作为独立生成元，实际上各个维数的半单模足够生成全部代数，且彼此没有多项式关系。本章用幂零算子的核过滤证明这一事实，并建立到通常对称函数环的归一化同构。有限域旗标计数在该同构下转化成参数 $t=q^{-1}$ 的竖条 Pieri 规则；循环模则恰好对应第三十六章的变形单行函数。

## 97.1 半单词的核过滤三角性

记 $E_r=u_{(1^r)}$（$r\ge1$），$E_0=1$。给分拆 $\lambda$ 的共轭列长记 $c_i=\lambda'_i$，$i=1,\ldots,L=\lambda_1$。考虑单项式
$$
 E_\lambda^{\mathrm{col}}=E_{c_L}\cdots E_{c_1}.
 \tag{97.1}
$$
按 Hall 乘法的旗标解释，某 $u_\nu$ 的系数是 $M_\nu$ 中子模旗标
$$
 0=U_0\subseteq U_1\subseteq\cdots\subseteq U_L=M_\nu
$$
的个数，其中 $\dim(U_i/U_{i-1})=c_i$ 且 $T(U_i)\subseteq U_{i-1}$，即各相邻商半单。由递推得 $T^i(U_i)=0$，于是 $U_i\subseteq\ker T^i$。所以非零系数必满足
$$
 \sum_{j\le i}\nu'_j=\dim\ker T^i|_{M_\nu}
 \ge \dim U_i=\sum_{j\le i}c_j
 \quad(1\le i\le L).
 \tag{97.2}
$$
当 $i>L$ 时右侧等于总维数，若旗标存在则 $T^L=0$，故仍等号成立。

对 $\nu=\lambda$，核过滤本身是一个满足条件的旗标，维数均与要求相同。反过来 (97.2) 在此情形处处取等，$U_i\subseteq\ker T^i$ 及维数相同强迫 $U_i=\ker T^i$。因此相应旗标恰唯一。于是
$$
 E_\lambda^{\mathrm{col}}=u_\lambda+
   \sum_{\substack{\nu\ne\lambda\\\sum_{j\le i}\nu'_j\ge
                         \sum_{j\le i}\lambda'_j\ \forall i}}
      a_{\lambda,\nu}u_\nu .
 \tag{97.3}
$$
固定总维数后分拆有限，按核维数的各级累加比较定义偏序；若所有累加都相等则分拆相同，故确为偏序。取其任一线性扩充，(97.3) 为首项系数一、其余严格在一侧的单位三角矩阵。因此每个总维数中，全部半单词 $E_\lambda^{\mathrm{col}}$ 是一组整数基。

**定理。** 经典 Hall 代数 $\mathcal H_q$ 是多项式环 $\mathbb Z[E_1,E_2,E_3,\ldots]$，其中 $E_r$ 的次数为 $r$。

证明是：自由多项式环的次数 $n$ 单项式按其指数多重集（即一个 $n$ 的分拆）编号，它们的像恰为 (97.1) 的全部半单词。前述单位三角性保证在每个次数上单项式的像为整数基。因此自然代数映射逐次双射，没有遗漏或额外关系。

## 97.2 归一化到对称函数环

在分拆上定义
$$
 n(\lambda)=\sum_{j\ge1}(j-1)\lambda_j
 =\sum_{i\ge1}\binom{\lambda'_i}{2}.
 \tag{97.4}
$$
第二式来自计数杨图中同列、处于上下关系的格对。特别地 $n(1^r)=\binom r2$。

令 $\Lambda_{\mathbb Q}$ 为通常稳定对称函数环，基本对称函数 $e_r$ 为代数上自由的生成元（对固定次数可由有限变量的基本对称多项式定理得到）。由上一节的多项式结构，唯一分次代数同构
$$
 \Phi:\mathcal H_q\otimes\mathbb Q\longrightarrow\Lambda_{\mathbb Q},
 \qquad E_r\longmapsto q^{-\binom r2}e_r
 \tag{97.5}
$$
存在。定义归一化的一组对称函数
$$
 P_\lambda^{\mathrm H}(x;q^{-1})=q^{n(\lambda)}\Phi(u_\lambda).
 \tag{97.6}
$$
这确为基，因为 $u_\lambda$ 是一组基且缩放非零；并且 $P_{(1^r)}^{\mathrm H}=e_r$。

下一步证明该归一化精确除掉了 Hall 计数中所有整体 $q$ 幂，只留下 Gaussian 多项式在逆参数上的值。

## 97.3 半单 Hall 乘法转为竖条 Pieri 规则

用上一章记号 $r_i=\lambda'_i-\mu'_i$、$s_i=\sum_{j\ge i}r_j$、$m_i=\lambda'_i-\lambda'_{i+1}$。对合法竖条 $\lambda/\mu$（大小 $r$），公式 (96.6) 给出 Hall 系数。将它代入
$$
 P_\mu^{\mathrm H}e_r
 =\sum_\lambda
 q^{n(\mu)+\binom r2-n(\lambda)}
 F_{\mu,(1^r)}^\lambda(q)P_\lambda^{\mathrm H}.
 \tag{97.7}
$$
利用 Gaussian 二项式的倒数参数恒等式
$$
 {m\brack r}_q=q^{r(m-r)}{m\brack r}_{1/q}
$$
（从乘积表达逐项提取 $q$ 幂），其中来自 (96.6) 与这些二项式的合计指数为
$$
 \begin{aligned}
 A&=\sum_i r_i(\lambda'_{i+1}-s_{i+1})
                      +\sum_i r_i(m_i-r_i)\\
  &=\sum_i r_i\lambda'_i-\sum_i r_i s_i.
 \end{aligned}
$$
而 $\sum_i r_i s_i=\sum_{i\le j}r_i r_j=(r^2+\sum_i r_i^2)/2$。由 (97.4)、$\mu'_i=\lambda'_i-r_i$，
$$
 n(\lambda)-n(\mu)=\sum_i(r_i\lambda'_i-r_i(r_i+1)/2).
$$
比较它与 $A+\binom r2$ 可见完全相等，因为 $\sum_i r_i=r$。所以 (97.7) 中全部 $q$ 幂抵消。令 $t=q^{-1}$，得到
$$
 \boxed{P_\mu^{\mathrm H}(x;t)e_r
 =\sum_{\substack{\lambda/\mu\text{ 为竖条}\\|\lambda/\mu|=r}}
       \left(\prod_i{m_i(\lambda)\brack
                     \lambda'_i-\mu'_i}_t\right)
       P_\lambda^{\mathrm H}(x;t).}
 \tag{97.8}
$$
这就是 Hall–Littlewood 的竖条 Pieri 规则。也可反过来把此式作为 Hall–Littlewood 基的一种定义：初值 $P_\varnothing=1$，在每个次数中反复乘基本函数 $e_r$，沿 (97.3) 的同一核过滤偏序得到单位三角变换。

具体而言，$e_{c_L}\cdots e_{c_1}$ 到 $P_\nu^{\mathrm H}$ 的变换矩阵，按规则 (97.8) 递归求得的系数都是 $t$ 的多项式（Gaussian 二项式按通常递推为多项式）。(97.3) 与归一化 (97.4)–(97.6) 表明在每个 $t=1/q$ 时矩阵单位三角，其对角为一（因为 $n(\lambda)=\sum_i\binom{c_i}{2}$）。这些参数有无穷多个不同值，故非允许位置的多项式恒为零，对角多项式恒为一。此矩阵在 $\mathbb Z[t]$ 上可逆，故对形式参数定义出一组唯一基，专门化到 $t=1/q$ 就是 Hall 构造。令 $t=0$，每个合法 Gaussian 系数为一，退化成第五、七章的 Schur 竖条规则；按同一三角唯一性它在 $t=0$ 时成为 Schur 基。这些结论无须先以顶点算子定义全部多行函数。

## 97.4 全部模求和的生成函数

在 $\mathcal H_q[[z]]$ 中记
$$
 U(z)=\sum_{\lambda} u_\lambda z^{|\lambda|},\qquad
 E(z)=\sum_{r\ge0}(-1)^r q^{\binom r2} E_r z^r.
$$
每个次数上只有有限个分拆。计算 $U(z)E(z)$ 中 $u_\lambda z^{|\lambda|}$ 的系数：它是
$$
 \sum_r(-1)^r q^{\binom r2}{\ell(\lambda)\brack r}_q,
$$
因为求和遍历所有商型，只需数 $\ker T$ 中任意维数的子空间，而 $\dim\ker T=\ell(\lambda)$。有限 Gaussian 二项式定理给
$$
 \sum_{r=0}^l(-w)^r q^{\binom r2}{l\brack r}_q
 =\prod_{j=0}^{l-1}(1-wq^j).
 \tag{97.9}
$$
这是由子空间计数递推
$$
 {l\brack r}_q={l-1\brack r}_q+q^{l-r}{l-1\brack r-1}_q
$$
归纳得到的：按某固定超平面中是否包含该子空间分组；非包含时选 $r-1$ 维交空间，再选提升一维所需 $q^{l-r}$ 种图参数；代入递推即与乘上最后因子一致。取 $w=1$，若 $l>0$ 乘积含 $1-1=0$，若 $l=0$ 为空积一。因此
$$
 U(z)E(z)=1.
 \tag{97.10}
$$
在 $\Phi$ 下，$E(z)$ 变为 $\sum_r(-1)^r e_rz^r=\prod_i(1-x_i z)$；所以 $\Phi(U(z))=\prod_i(1-x_i z)^{-1}$，即普通完全对称函数的生成式。这也与每个次数的全部分拆归一化求和一致。

## 97.5 循环模对应变形单行函数

再令
$$
 E_t(z)=\sum_{r\ge0}(-t)^r q^{\binom r2}E_r z^r
 \qquad(t=q^{-1}).
$$
用同样系数计算，$U(z)E_t(z)$ 的 $u_\lambda z^{|\lambda|}$ 系数为 $\prod_{j=0}^{\ell(\lambda)-1}(1-tq^j)$。当 $\ell(\lambda)\ge2$ 时，因 $j=1$ 的因子为零，该系数消失；当 $\ell(\lambda)=1$ 时只有 $1-t$；空分拆仍给一。因而
$$
 U(z)E_t(z)=1+(1-t)\sum_{r\ge1}u_{(r)}z^r.
$$
应用 $\Phi$，由 (97.10) 得
$$
 1+(1-t)\sum_{r\ge1}\Phi(u_{(r)})z^r
  =\prod_i\frac{1-tx_i z}{1-x_i z}.
$$
根据第三十六章的记号，右边就是 $\sum_{r\ge0}q_r(x;t)z^r$。因 $n((r))=0$，得到
$$
 \boxed{P_{(r)}^{\mathrm H}(x;t)=\Phi(u_{(r)})
       =\frac{q_r(x;t)}{1-t}\quad(r\ge1).}
 \tag{97.11}
$$
此处 $q_r(x;t)$ 是第三十六章的对称函数而非有限域大小的幂。这样单行生成函数、竖条 Pieri 规则和半单多项式生成元彼此相容，有限域子空间计数与对称函数变形之间的联系得到了构造证明。

## 习题

<div data-mb-exercise="ch97-ex01">

对 $\lambda=(3,2)$，写出半单词 (97.1)，证明它在 $u_{(3,2)}$ 处系数为一，并说明 $u_{(4,1)}$ 为什么不可能出现。

</div>

<div data-mb-exercise="ch97-ex02">

在大小二的分拆中，用上一章 $u_{(1)}^2$ 与 $\Phi$ 求 $P_{(2)}^{\mathrm H}$ 的基本对称函数表达，并化成 $m_{(2)},m_{(1,1)}$ 的表达以核对 (97.11)。

</div>

<div data-mb-exercise="ch97-ex03">

取 $\mu=(2)$、$r=1$，用 (97.8) 计算 $P_{(2)}^{\mathrm H}e_1$ 的全部项；再根据两个可能的模类型用 (96.6) 核对归一化因子。

</div>

<div data-mb-exercise="ch97-ex04">

利用 (97.9)–(97.10)，解释为什么全体 $n$ 维幂零型的和 $\sum_{\lambda\vdash n}u_\lambda$ 在 $\Phi$ 下等于完全对称函数 $h_n$。在 $n=2$ 处直接核对。

</div>

<div data-mb-exercise="ch97-ex05">

令 $t=q^{-1}$。对 $\mu=(1,1)$、$r=2$，列出所有允许的竖条 $\lambda/\mu$，并计算 (97.8) 的对应系数。令 $t=0$，比较 Schur 竖条乘法的结果。

</div>
