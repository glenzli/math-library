# 第三百三十七章　换位的剪接算子与 Schur 函数的内容特征值：为什么乘一个换位只需要拆开或合并两个循环？

对称群中乘一个换位看似只修改两个元素的排列值，但在循环分解中，它必有且只有两种效果：把一个循环剪开成两个，或把两个不同循环接起来。把这些变化按循环长度计数，并使用幂和函数记录循环型，得到一个二阶微分算子。这个算子在 Schur 基下恰为对角形式，其特征值是 Young 图每个格的内容 $j-i$ 之和。于是整个对称群的换位中心类和对一个不可约表示的作用，可以直接由对应 Young 图形算出。

## 337.1 一个换位对循环型的影响

设 $\pi\in S_n$，取两个不同元素 $u,v$，在左边乘换位 $\tau=(uv)$。若 $u,v$ 属于 $\pi$ 的两个不同循环，长度分别为 $a,b$，则 $\tau\pi$ 将两个循环接成一个长度 $a+b$ 的循环；若二者属于同一循环，长度为 $k$，则将它分割为两个非空循环，大小之和为 $k$。

可以用箭头验证这一点：在排列的有向循环图中，左乘 $(uv)$ 交换原本指向 $u$ 与指向 $v$ 的两条边的目标，其余边不动。若来自两个循环，这两条边交叉接合后形成一条完整的长循环；若来自同一循环，这次交叉改接将原来两点之间的两段有向路径分别闭合，正好得到两个循环。

若选取两个不同循环，各自长度为 $a,b$，产生合并的换位数为 $ab$，因为分别从两个循环任取一个元素即得到唯一换位。若选取单个长度 $k=a+b$ 的循环，要求分割成长度 $a,b$ 的循环，则从循环中任选起点 $u$，沿循环走 $a$ 步到 $v$。当 $a\ne b$ 时，所有 $k$ 个起点产生不同换位，恰覆盖所需选择；当 $a=b$ 时，每个换位由它的两个端点各被计一次，因此所需换位数为 $k/2$。

这两个局部计数是后续算子的全部来源。

## 337.2 幂和变量中的剪接微分算子

用[第 327 章](327_hall_inner_product_and_skew_schur_functions.md)的幂和函数 $p_j$ 作为稳定对称函数的代数生成元（有理系数）。在固定加权次数中，可把它们当成独立的多项式变量，其加权次数为 $\deg p_j=j$。定义算子
$$
 \mathcal D=
 \frac12\sum_{a,b\ge1}
 \left((a+b)p_ap_b\frac{\partial}{\partial p_{a+b}}
       +abp_{a+b}\frac{\partial^2}{\partial p_a\partial p_b}\right).
 \tag{337.1}
$$
每个齐次多项式中只有有限多个非零项。第一类项将长度 $a+b$ 的循环拆成两段，第二类项把长度 $a,b$ 的循环合并，故称剪接（cut-and-join）算子。

**引理。** 令 $\pi$ 的循环型为 $\nu$，则
$$
 \mathcal D p_\nu=\sum_{\tau\text{ 为换位}}p_{\operatorname{type}(\tau\pi)}.
 \tag{337.2}
$$

**证明。** 对任一幂和单项式 $p_\nu=\prod_j p_j^{m_j(\nu)}$，一阶微分 $\partial_{p_{a+b}}$ 恰选择一个长度 $a+b$ 的循环，乘 $p_ap_b$ 恢复拆开的两段。若 $a\ne b$，求和中 $(a,b)$ 与 $(b,a)$ 两项合计贡献 $a+b$，若 $a=b$ 仅贡献 $(a+b)/2$，与前一节单循环计数一致。

第二类项的二阶微分恰选择两个不同循环；当 $a=b$ 时系数为 $m_a(m_a-1)$，而非 $m_a^2$，确保不是重复选择同一循环。两种选择次序在整个求和中均被计入，所以前因子 $1/2$ 使每一对不同循环只计一次。每一对循环有 $ab$ 个换位选择，乘上 $p_{a+b}$ 恢复合并后的循环。对所有换位选择分类，得到式 (337.2)。证毕。

例如
$$
 \mathcal D p_1^3=3p_2p_1,\quad
 \mathcal D(p_2p_1)=p_1^3+2p_3,\quad
 \mathcal D p_3=3p_2p_1.
$$
第一个式子表示 $S_3$ 的恒等排列乘三个不同换位，均得到循环型 $(2,1)$。

## 337.3 从中心类和到不可约表示的标量

对称群群代数中定义换位类和
$$
 C_n=\sum_{1\le a<b\le n}(ab).
$$
共轭只会重新排列所有换位，所以 $C_n$ 是中心元。对任意不可约复表示 $V^\lambda$，由 Schur 引理，其作用必为某个标量 $c_\lambda$ 乘恒等算子。若 $\chi^\lambda$ 为特征标，则
$$
 \sum_{\tau\text{ 为换位}}\chi^\lambda(\tau\pi)
 =c_\lambda\chi^\lambda(\pi).
 \tag{337.3}
$$

我们说明通过 Frobenius 特征映射，此等式恰对应 $\mathcal D$ 的特征值关系。记 $N_{\nu\mu}$ 为固定一个循环型 $\nu$ 的排列左乘换位后得到循环型 $\mu$ 的换位个数。对所有循环型 $\nu$ 的排列 $\pi$ 与满足条件的换位形成的有序对，映射 $(\pi,\tau)\mapsto(\tau\pi,\tau)$ 为对合。因为循环型 $\nu$ 的共轭类大小是 $n!/z_\nu$，所以
$$
 \frac{N_{\nu\mu}}{z_\nu}
 =\frac{N_{\mu\nu}}{z_\mu}.
 \tag{337.4}
$$
因此对任意类函数 $f$，若定义 $(Cf)(\pi)=\sum_\tau f(\tau\pi)$，由式 (337.2) 及[第 331 章 Frobenius 特征映射](331_frobenius_characteristic_and_induction_product.md)可得
$$
 \operatorname{ch}_n(Cf)=\mathcal D\operatorname{ch}_n(f).
$$
确实，右侧在 $p_\mu$ 上的系数为 $\sum_\nu f(\nu)N_{\nu\mu}/z_\nu$，用式 (337.4) 便等于 $(Cf)(\mu)/z_\mu$。结合[第 332 章不可约表示的 Schur 识别](332_schur_characters_young_rule_and_branching.md)，式 (337.3) 给
$$
 \mathcal D s_\lambda=c_\lambda s_\lambda.
 \tag{337.5}
$$
下一步将通过双交替行列式直接计算这个标量。

## 337.4 剪接算子的有限变量表达

在 $m$ 个变量 $X=(x_1,\ldots,x_m)$ 中令 $E_i=x_i\partial_{x_i}$，且 $E=\sum_iE_i$。对于固定次数 $n$，选择 $m\ge n$，从而幂和多项式的稳定表达可以无歧义地在有限变量中核对。定义算子
$$
 L_m=\frac12\sum_i E_i^2+
     \frac12\sum_{i<j}\frac{x_i+x_j}{x_i-x_j}(E_i-E_j)
       -\frac m2 E.
 \tag{337.6}
$$
式中间一项虽含分母，但若作用于对称多项式，则 $(E_i-E_j)f$ 在交换 $i,j$ 时变号，因而可被 $x_i-x_j$ 整除。

**引理。** $L_m$ 在对称多项式上的作用与 $\mathcal D$ 一致。

**证明。** 先作用于 $p_k=\sum_i x_i^k$。有 $\sum_i E_i^2p_k=k^2p_k$ 及 $Ep_k=kp_k$。另外
$$
 \frac{(x_i+x_j)(x_i^k-x_j^k)}{x_i-x_j}
 =x_i^k+x_j^k+2\sum_{a=1}^{k-1}x_i^a x_j^{k-a}.
$$
对 $i<j$ 求和，前两项合计为 $(m-1)p_k$，后面双和为
$$
 \sum_{a=1}^{k-1}(p_ap_{k-a}-p_k).
$$
所以式 (337.6) 中三个线性贡献合并，含 $p_k$ 的项彼此消去，得到
$$
 L_mp_k=\frac k2\sum_{a=1}^{k-1}p_ap_{k-a}.
$$
这正是 $\mathcal Dp_k$ 的拆分项。

对一般幂和多项式 $F(p_1,p_2,\ldots)$，式 (337.6) 中只有 $\frac12\sum_i E_i^2$ 会通过链式法则产生 $F$ 关于幂和变量的二阶导数，其贡献为
$$
 \frac12\sum_{a,b\ge1}\left(\sum_i(E_ip_a)(E_ip_b)\right)
              \partial_{p_a}\partial_{p_b}F
 =\frac12\sum_{a,b\ge1}abp_{a+b}
              \partial_{p_a}\partial_{p_b}F.
$$
其余都是一阶项，而它们的合计由已算出的 $L_mp_k$ 给出，恰等于式 (337.1) 的第一类项。因此两个算子一致。证毕。

## 337.5 Vandermonde 共轭与格内容和

记 $\Delta=\prod_{i<j}(x_i-x_j)$ 及 $\delta_i=m-i$。令
$$
 Q_m(f)=\Delta^{-1}\frac12\sum_i E_i^2(\Delta f).
$$
由 Leibniz 法则、$E_i\Delta/\Delta=\sum_{j\ne i}x_i/(x_i-x_j)$，有
$$
 Q_m(f)=\frac12\sum_i E_i^2f+
   \sum_i\frac{E_i\Delta}{\Delta}E_if+
   \frac12\sum_i\frac{E_i^2\Delta}{\Delta}f.
$$
对第二项按每一对变量分组，
$$
 \frac{x_iE_i-x_jE_j}{x_i-x_j}
 =\frac12(E_i+E_j)+\frac12\frac{x_i+x_j}{x_i-x_j}(E_i-E_j).
$$
故第二项合计为 $(m-1)Ef/2$ 加上式 (337.6) 的中间项。最后，Vandermonde 行列式的每个单项式的指数都是 $\delta$ 的某个排列，因此 $\sum_i E_i^2\Delta=(\sum_i\delta_i^2)\Delta$。综合得到
$$
 \mathcal D=Q_m-\frac{2m-1}{2}E-\frac12\sum_i\delta_i^2.
 \tag{337.7}
$$

现在根据[双交替行列式公式](153_schur_bialternants_and_hook_content.md)，
$$
 \Delta s_\lambda=\det(x_j^{\lambda_i+\delta_i})_{i,j=1}^m.
$$
其中每个单项式指数都是 $(\lambda_i+\delta_i)_{i=1}^m$ 的排列。因此 $\sum_i E_i^2$ 在这个行列式上作用为标量 $\sum_i(\lambda_i+\delta_i)^2$。而 $s_\lambda$ 的次数为 $n=|\lambda|$，所以 $Es_\lambda=ns_\lambda$。式 (337.7) 给
$$
 \begin{aligned}
 \mathcal Ds_\lambda
 &=\frac12\left[\sum_i(\lambda_i+\delta_i)^2
         -\sum_i\delta_i^2-(2m-1)n\right]s_\lambda\\
 &=\frac12\left[\sum_i\lambda_i(\lambda_i-2i+1)\right]s_\lambda.
 \end{aligned}
$$
第 $i$ 行的格 $(i,j)$ 的内容定义为 $j-i$，该行总和为 $\lambda_i(\lambda_i-2i+1)/2$。由此得到

**定理。** 对任意划分 $\lambda\vdash n$，
$$
 c_\lambda=\sum_{(i,j)\in\lambda}(j-i)
          =b(\lambda')-b(\lambda).
 \tag{337.8}
$$
这里 $b(\lambda)=\sum_i(i-1)\lambda_i$，转置形状满足 $b(\lambda')=\sum_j(j-1)\lambda'_j=\sum_i\binom{\lambda_i}{2}$。因此式 (337.8) 既是 Schur 函数在剪接算子下的特征值，也是 $S_n$ 换位中心类和在不可约表示 $V^\lambda$ 上的作用标量。

例如 $\lambda=(3,1)$ 的内容是零、一、二、负一，故 $c_\lambda=2$。$S_4$ 的标准表示维数三，在每个换位处特征标值一，六个换位的和迹为六；标量二乘维数三也给六，直接核对了这个特征值。对称地，转置形状 $(2,1,1)$ 的内容和为负二，与符号扭转在每个换位上变号一致。

## 习题

<div data-mb-exercise="ch337-ex01">

对 $\pi=(1234)$，直接把六个换位按剪开后的循环大小分类，求 $\mathcal Dp_4$，并用式 (337.1) 核对。

</div>

<div data-mb-exercise="ch337-ex02">

对排列 $(12)(34)$，分别统计同一循环内和两个循环之间的换位，求 $\mathcal Dp_2^2$。说明为什么二阶导数项使用两个不同的循环而不是重复选择同一个循环。

</div>

<div data-mb-exercise="ch337-ex03">

计算 $\lambda=(4),(3,1),(2,2),(2,1,1),(1^4)$ 的内容和。利用式 (337.3) 在恒等元素处的取值，预测这些不可约表示在一个换位处的字符值，并用已知维数核对。

</div>

<div data-mb-exercise="ch337-ex04">

在 $m=2$ 的有限变量中，用式 (337.6) 直接作用于 $s_{(2)}=x_1^2+x_1x_2+x_2^2$ 与 $s_{(1,1)}=x_1x_2$，核对其特征值分别为一和负一。

</div>

<div data-mb-exercise="ch337-ex05">

利用式 (337.4) 证明剪接算子在 Hall 内积下自伴。进一步说明为什么当 $\lambda$ 为自共轭划分时，换位中心类和在 $V^\lambda$ 上的作用必为零。

</div>
