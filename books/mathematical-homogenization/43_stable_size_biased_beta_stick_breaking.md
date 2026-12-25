# 第四十三章　先按热阻比例抽走一个原子，再抽走下一个，为什么剩余比例能写成独立 Beta 变量

上一章给出独立样本命中同一随机原子的分块概率。现在研究权重本身的一个随机排列：先从全部归一化热阻中按质量比例选择一个原子，接着从余下原子中按重新归一化的比例选择，依次进行。虽然原始 Poisson 大小归一化后高度相关，但这一按质量选出的排列有非常简洁的表示：每一步在剩余总质量中取走的比例是独立的、参数随选择次序改变的 Beta 随机变量。我们直接从泊松点的多点删除恒等式证明这一事实，而不预设相关的随机分拆定理。

## 43.1　按质量选择和剩余比例

沿用稳定原子大小 $J_j$、总量 $Z$ 与比例 $p_j=J_j/Z$。给定这些大小，作无放回的按质量选择：第一步选择指标 $j_1$ 的概率为 $p_{j_1}$，若已经选择互异的 $j_1,\dots,j_{\ell-1}$，则下一步选择未选指标 $j$ 的概率
$$
 \frac{p_j}{1-\sum_{i<\ell}p_{j_i}} .
$$
记选中大小 $R_\ell=J_{j_\ell}$，相对剩余质量取出的比例为
$$
 V_\ell=\frac{R_\ell}{Z-\sum_{i<\ell}R_i},\qquad
 P_\ell=\frac{R_\ell}{Z}
       =V_\ell\prod_{i<\ell}(1-V_i).
 \tag{43.1}
$$
几乎必然有无限个原子（任意固定有限数量的原子不足以容纳随阈值趋零而发散的 Poisson 点数），且每个原子正，所以有限次选择后余量仍正，$V_\ell\in(0,1)$。

**引理 43.1（多点删除公式）。** 对 Poisson 点过程的任意非负可测函数 $G(r_1,\dots,r_k,\Pi')$，其中 $\Pi'$ 表示删除所选点后的点配置，有
$$
 \mathbb E\sum_{j_1,\dots,j_k}^{\ne}
     G(J_{j_1},\dots,J_{j_k},\Pi\setminus\{j_1,\dots,j_k\})
 =\int\cdots\int
      \mathbb E G(r_1,\dots,r_k,\Pi)
      \prod_{i=1}^k\nu(dr_i).
 \tag{43.2}
$$

**证明。** 先限制所选点在有限强度带内，并条件于带外整个配置。带内 Poisson 点数为 $N$、条件于点数独立同分布。按有序互异指标选 $k$ 个，剩余 $N-k$ 个与被选的大小独立（条件于 $N$）。在 Poisson 点数求和中，用
$(m)_k\Pr(N=m)=\lambda^k\Pr(N=m-k)$，即将剩余带内点数换成原同参数 Poisson 分布。所选点各自按 $\nu/\lambda$ 积分，因子 $\lambda^k$ 恰抵消归一化，从而右端剩余配置具有原带内 Poisson 法并与外部独立。最后让所选点的有限带扩大到全大小轴，非负的求和及积分逐渐增加，得到 (43.2)。证毕。

应用于按质量选择的有序指标和，选定 $r_1,\dots,r_k$、余下全部大小总量为 $z$，其条件选择概率恰为
$$
 \prod_{i=1}^k\frac{r_i}{z+\sum_{j=i}^k r_j}.
$$
删掉这些被选点之后，(43.2) 右端的余下配置具有原 Poisson 法，其总质量因此仍具有 $Z$ 的无条件分布；这是一条用于积分的删除公式，不是说实际选择之后的余量与选择变量独立。

## 43.2　从大小变量变到逐次取出的比例

**定理 43.2（独立 Beta 断棒律）。** 依 (43.1) 定义的全部 $V_i$ 相互独立，且
$$
 V_i\sim\operatorname{Beta}(1-\alpha,i\alpha),\qquad i\ge1.
 \tag{43.3}
$$
Beta$(a,b)$ 的密度定义为 $v^{a-1}(1-v)^{b-1}/B(a,b)$，$0<v<1$，其中 $B(a,b)=\Gamma(a)\Gamma(b)/\Gamma(a+b)$。

**证明。** 对固定正整数 $k$ 与非负测试函数 $f$，先将按大小选择的条件概率乘进有序点和，再应用 (43.2)。记所剩配置的总量为 $z$，积分中的第 $i$ 步剩余总量为
$$
 T_i=z+\sum_{j=i}^k r_j,\qquad v_i=r_i/T_i.
$$
于是选择概率为 $\prod_i r_i/T_i$，乘 $k$ 个大小强度 $\prod_i\alpha r_i^{-1-\alpha}dr_i$，联合积分的权密度为 $\alpha^k\prod_i r_i^{-\alpha}T_i^{-1}dr_i$。对给定 $z>0$ 作换元
$$
 T_i=\frac{z}{\prod_{j=i}^k(1-v_j)},\qquad r_i=\frac{z v_i}{\prod_{j=i}^k(1-v_j)}.
$$
它从 $(0,1)^k$ 光滑双射到 $(0,\infty)^k$，可按 $i=k,\dots,1$ 递推反求，每个 $r_i$ 只依赖 $v_i,\dots,v_k$。Jacobian 为三角矩阵的行列式，且
$$
 \frac{\partial r_i}{\partial v_i}=\frac{T_i}{1-v_i},\qquad
 \prod_i r_i^{-\alpha}T_i^{-1}\,dr_i
       =z^{-k\alpha}\prod_{i=1}^k v_i^{-\alpha}(1-v_i)^{i\alpha-1}dv_i .
 \tag{43.4}
$$
第二式中 $(1-v_i)$ 的幂来自前 $i$ 个大小 $r_j$ 的因子，各给 $\alpha$，再由 Jacobian 减一。

由删除公式，$z$ 的积分采用原总量 $Z$ 的分布。因此 $V_1,\dots,V_k$ 的联合密度为
$$
 \alpha^k\mathbb EZ^{-k\alpha}
      \prod_{i=1}^k v_i^{-\alpha}(1-v_i)^{i\alpha-1}.
$$
利用 Gamma 积分及 (42.1)，对 $q>0$，
$$
 \mathbb E Z^{-q}
 =\frac{1}{\Gamma(q)}
        \int_0^\infty t^{q-1}e^{-c_\alpha t^\alpha}dt
 =\frac{c_\alpha^{-q/\alpha}\Gamma(q/\alpha)}
                {\alpha\Gamma(q)}.
$$
取 $q=k\alpha$，联合密度前的系数为
$\alpha^{k-1}\Gamma(k)/[\Gamma(k\alpha)c_\alpha^k]$。另一方面，
$$
 \prod_{i=1}^k\frac1{B(1-\alpha,i\alpha)}
 =\prod_{i=1}^k\frac{\Gamma(1+(i-1)\alpha)}
                         {\Gamma(1-\alpha)\Gamma(i\alpha)}
 =\frac{\alpha^{k-1}\Gamma(k)}{\Gamma(k\alpha)c_\alpha^k}.
$$
其中对 $i\ge2$ 使用 $\Gamma(1+(i-1)\alpha)=(i-1)\alpha\Gamma((i-1)\alpha)$，使乘积望远镜相消。于是联合密度完全分解为 $k$ 个所述 Beta 密度的乘积。每个有限 $k$ 都成立，故全部比例独立，得 (43.3)。证毕。

这种构造称为参数 $(\alpha,0)$ 的 GEM（按质量排列的断棒）表示；将所有 $P_i$ 按大小重新从大到小排序得到的概率权重分布通常记作 $\operatorname{PD}(\alpha,0)$。这里是从稳定 Poisson 大小及选择机制直接导出，并非将这两个名称当作未证明的输入。注意 Beta 变量 $V_i$ 本身不是各原子在原先总量中的权重；后者还要乘之前所有剩余比例。

## 43.3　每一步取走多少，余量会不会消失

由 Beta 的期望公式，
$$
 \mathbb E V_i=\frac{1-\alpha}{1+(i-1)\alpha},\qquad
 \mathbb E(1-V_i)=\frac{i\alpha}{1+(i-1)\alpha}.
 \tag{43.5}
$$
令 $T_m'=\prod_{i=1}^m(1-V_i)$ 为前 $m$ 次选择后的相对剩余质量。由独立性，
$$
 \mathbb E T_m'=
 \prod_{i=1}^m\frac{i\alpha}{1+(i-1)\alpha}
 =\frac{\Gamma(m+1)\Gamma(1/\alpha)}{\Gamma(m+1/\alpha)}
 \sim \Gamma(1/\alpha)m^{1-1/\alpha}.
 \tag{43.6}
$$
最后用 Gamma 比值渐近。因为 $0<\alpha<1$，指数为负；又 $T_m'$ 非增、非负，存在几乎必然极限，由有界收敛该极限的期望为零，故几乎必然等于零。因此 $\sum_{i=1}^\infty P_i=1$；这个按质量选择的排列确实耗尽所有原子的质量，且所有原子都被选到，因为若漏掉任一严格正原子，余量就不会趋零。

特别地，首个按质量选中原子的原始总量占比 $P_1=V_1$ 服从 Beta$(1-\alpha,\alpha)$，均值 $1-\alpha$。这也可独立从第四十一章的平方和得到：给定全部 $p_j$，首次选择的权重期望为 $\sum_j p_j\cdot p_j=\sum_jp_j^2$，再取期望得到 $1-\alpha$，与 (43.5) 一致。

利用独立性，还可计算第 $i$ 个原子的平均原总量占比：
$$
 \mathbb E P_i
       =\frac{1-\alpha}{1+(i-1)\alpha}
           \frac{\Gamma(i)\Gamma(1/\alpha)}{\Gamma(i-1+1/\alpha)} .
 \tag{43.7}
$$
它描述的是按质量随机选择的顺序中第 $i$ 个原子的平均质量，而不是排序后第 $i$ 大原子的平均质量。按大小排序的统计与按质量选择的统计必须区分。

## 43.4　位置标记不受按质量排列的影响

稳定热阻测度的原子还具有均匀空间位置 $X_j$。在第四十一章的构造中，每个有限强度大小带内，条件于大小集合，位置标记独立均匀；不同带之间也独立。可以用只依赖大小的方式枚举各带原子（几乎必然无大小相等，因为大小强度连续），因此整个可数位置标记族条件于大小配置独立均匀。

按质量选择只使用大小和独立于位置的随机化。因此给定所有大小与选中指标顺序，选中的不同位置仍具有独立均匀法；消去条件后，其联合分布也和选中的大小及 $V_i$ 独立。由前一节知该排列耗尽全部原子，故随机测度可按分布写为
$$
 \mathcal P=\sum_{i\ge1} V_i\prod_{j<i}(1-V_j)\,\delta_{U_i},
 \tag{43.8}
$$
其中 $U_i$ 独立均匀于 $[0,1]$、并与独立 Beta 序列 $V_i$ 独立。这给前文随机温度跳跃测度一个可分离的抽样表示：规定空间位置的混合规律从每次取出质量的比例分布中分开，但$p_j$ 在总和约束下仍彼此相关。

如果只保留前 $m$ 个按质量选择的项，漏掉的恰是余量 $T'_m$。对任意有界测试函数 $f$，
$$
 \left|\int f\,d\mathcal P-\sum_{i=1}^m P_i f(U_i)\right|
          \le\|f\|_\infty T'_m .
 \tag{43.9}
$$
故 (43.6) 给截断测试函数积分的平均绝对误差上界。这个有限截断界不意味着用连续温度曲线在一致范数内逼近含跳跃的极限；它只控制未选原子对积分与累积质量的遗漏。

## 习题

<div data-mb-exercise="ch43-ex01">

**练习 43.1。** 对 $\alpha=1/2$，求 $V_1,V_2$ 的分布参数与期望，并求 $\mathbb EP_1,\mathbb EP_2$。

</div>

<div data-mb-exercise="ch43-ex02">

**练习 43.2。** 利用 $\mathbb E V_1$ 的条件意义推导 $\mathbb E\sum_jp_j^2=1-\alpha$。再求 $\mathbb E\sum_jp_j^3$，与 Beta 二阶矩核对。

</div>

<div data-mb-exercise="ch43-ex03">

**练习 43.3。** 当 $\alpha=1/2$ 时，由 (43.6) 得出 $\mathbb E T'_m$ 的简洁式，并求让该平均余量不超过 $0.01$ 所需的最小 $m$。

</div>

<div data-mb-exercise="ch43-ex04">

**练习 43.4。** 对任意 $x\in[0,1]$，证明截断后的累计质量 $\sum_{i=1}^m P_i\mathbf1_{\{U_i\le x\}}$ 的均值，并求该值与完整累计质量均值之差。

</div>

<div data-mb-exercise="ch43-ex05">

**练习 43.5。** 直接利用 (43.4) 的变量关系，在 $k=2$ 时写出 $r_1,r_2$ 及 Jacobian，核对联合密度中两个 $1-v_i$ 的指数。

</div>
