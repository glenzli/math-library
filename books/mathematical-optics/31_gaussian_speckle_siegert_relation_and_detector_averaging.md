# 第三十一章　粗糙面上的亮暗颗粒，为什么多看几个像素也未必能平均掉

一束相干光照到细小起伏很多的表面，即使材料反射率近乎均匀，接收面上也能看到一团团不规则的亮暗斑点。亮斑不一定来自物体实际更白，而可能是许多复振幅相加的干涉结果。若相邻像素还共享同一份场相关，像素数就不是独立斑点数。本章从一个复高斯场模型推导单点光强、双点光强的相关与面积平均的精确方差。

## 31.1　场是高斯，并不意味着光强也是高斯

设 $Z_1,\ldots,Z_m$ 为零均值联合复高斯场取样。这里“复高斯”指实部、虚部合成实高斯向量，并假定圆对称的二阶条件 $\mathbb E[Z_j Z_k]=0$ 对所有 $j,k$ 成立。令
$$
 \Gamma_{jk}=\mathbb E[Z_j\bar Z_k],\qquad I_j=|Z_j|^2,\qquad
 \mu_j=\mathbb E I_j=\Gamma_{jj}.
$$
对于 $\mu_j>0$，条件 $\mathbb E[Z_j^2]=0$ 说明实、虚分量方差各为 $\mu_j/2$，且协方差零，故在高斯情况下独立。于是 $I_j/\mu_j$ 是半个两自由度卡方，即均值一的指数分布。单点光强的标准差等于均值，亮暗对比度（标准差除均值）为一。这是充分发展散斑模型中的结论，不是所有粗糙表面或有相干背景时都自动成立。可与 [Goodman 的散斑研究](https://doi.org/10.1364/JOSA.66.001145)对照。

**定理 31.1（Siegert 关系）。** 对上述场，
$$
 \operatorname{Cov}(I_j,I_k)=|\Gamma_{jk}|^2.
 \tag{31.1}
$$
当两均值都正，归一场相关 $g^{(1)}_{jk}=\Gamma_{jk}/\sqrt{\mu_j\mu_k}$ 和归一强度相关 $g^{(2)}_{jk}=\mathbb E(I_j I_k)/(\mu_j\mu_k)$ 满足 $g^{(2)}_{jk}=1+|g^{(1)}_{jk}|^2$。

**证明。** 若 $\mu_j=0$，则 $Z_j=0$ 几乎处处，关系平凡成立。否则写 $Z_k=b Z_j+V$，$b=\Gamma_{kj}/\mu_j$。这样 $\mathbb E[V\bar Z_j]=0$；又 $\mathbb E[VZ_j]=0$，所以实、虚交叉协方差全零，联合高斯保证 $V$ 与 $Z_j$ 独立。条件均值为 $\mathbb E[|Z_k|^2\mid Z_j]=|b|^2 I_j+\mathbb E|V|^2$。与 $I_j$ 取协方差，得 $|b|^2\operatorname{Var}(I_j)=|b|^2\mu_j^2=|\Gamma_{jk}|^2$。归一化即得第二句。$\square$

这里强度相关读到的是场相关的模平方，不保留它的复相位。因此强度相关相同的两个场，不一定有同一个复场相关；不能把两种测量互相替代。

## 31.2　探测器看见的是相关矩阵的特征值

设探测器线性加权求和 $S=\sum_j w_j I_j$，$w_j\ge0$，令 $W=\operatorname{diag}(w_j)$。则 $\mathbb E S=\sum_j w_j\mu_j$，由 (31.1) 得 $\operatorname{Var}S=\sum_{jk}w_j w_k|\Gamma_{jk}|^2$。

**命题 31.2（有效斑点个数）。** 若 $W^{1/2}\Gamma W^{1/2}$ 的非负特征值为 $\lambda_1,\ldots,\lambda_m$，则 $S$ 的分布与 $\sum_j\lambda_j E_j$ 相同，其中 $E_j$ 独立且为均值一的指数分布。当 $\mathbb E S>0$，
$$
 K_S^2=\frac{\operatorname{Var}S}{(\mathbb E S)^2}
       =\frac{\sum_j\lambda_j^2}{(\sum_j\lambda_j)^2},\qquad
 m_{\rm eff}=\frac1{K_S^2}\le \operatorname{rank}(W^{1/2}\Gamma W^{1/2}).
 \tag{31.2}
$$

**证明。** $S$ 是复向量 $W^{1/2}Z$ 的模长平方。用酉矩阵将其协方差对角化，不改变模长；变换后的互协方差为零，且变换保持 $\mathbb E[Z_jZ_k]=0$ 的条件，所以这些复高斯分量独立。每个非零分量的强度恰是特征值乘均值一的指数变量。独立求和给均值、方差；最后的不等式对非零特征值用 Cauchy–Schwarz 即得。$\square$

尤其是独立、均强、均权的 $m$ 个斑点给 $K_S=1/\sqrt m$；相关的探测点或极不相等的权重使有效个数减少。在极端的秩一情形，多取像素并没有增加独立强度样本。

## 31.3　探测区域变大以后，真正的单位是相关面积

设在平面接收坐标上，场空间平稳，$\Gamma(r)=\mathbb E[Z(x+r)\bar Z(x)]$，$\mu=\Gamma(0)>0$，$g(r)=\Gamma(r)/\mu$。对区域 $A$ 的平均光强 $\bar I_A=|A|^{-1}\int_A I(x)\,dx$（假定积分在均方下定义），利用 (31.1) 并换成相对位置 $r$，得到
$$
 \frac{\operatorname{Var}\bar I_A}{\mu^2}
   =\frac1{|A|}\int_{\mathbb R^2}|g(r)|^2
       \frac{|A\cap(A-r)|}{|A|}\,dr .
 \tag{31.3}
$$
若 $|g|^2$ 可积、$A=sA_0$ 随 $s\to\infty$ 等比放大且 $0<|A_0|<\infty$，重叠比例对固定 $r$ 趋于一（等价于集合指示函数在 $L^1$ 中对平移连续），又始终不超过一。支配收敛给出
$$
 |A|\,\operatorname{Var}(\bar I_A)/\mu^2\longrightarrow
 A_{\rm coh}:=\int_{\mathbb R^2}|g(r)|^2\,dr .
$$
因此大探测面的有效样本数近似为面积除以相关面积，而不是面积除以像素面积。

一个可算的远场模型用接收面空间频率坐标 $q=x/(\lambda z)$，并令照亮区域内的散射振幅在不同源位置 $u$ 不相关，其方差密度为 $p(u)\ge0$。远场 Fourier 叠加核为 $e^{-2\pi i q\cdot u}$；两点的场协方差只留下同一个源位置的配对，故 $g(r)=\widehat p(r)/\int p$，其中 $r$ 是两接收空间频率之差。用 Plancherel，在该坐标下 $A_{\rm coh}=\int p^2/(\int p)^2$；回到物理接收面还要乘 $(\lambda z)^2$。例如均匀照亮半径 $a$ 的圆，相关面积便为 $(\lambda z)^2/(\pi a^2)$。

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1　单点亮斑会有多亮。** 在 $\mu_j>0$ 的模型下求 $\mathbb P(I_j>x\mu_j)$（$x\ge0$），以及强度的二阶矩。

</div>

<div data-mb-exercise="ch31-ex02">

**31.2　两点平均什么时候几乎没有收益。** 设两点均值皆为 $\mu$，等权取强度平均，场相关为 $\rho=\Gamma_{12}/\mu$。求平均值的对比度平方，比较 $|\rho|=0$ 与 $|\rho|=1$。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3　有效样本数什么时候等于秩。** 用 (31.2) 的非零特征值给出 $m_{\rm eff}$ 取秩等号的条件，并解释两个均值不同的独立斑点为什么一般不足两个有效样本。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4　高斯照明的面积怎样换回探测面。** 若 $p(u)=\exp[-|u|^2/(2b^2)]$ 为二维照明方差密度，求 $\int p,\int p^2$ 与物理探测面的 $A_{\rm coh}$。

</div>

<div data-mb-exercise="ch31-ex05">

**31.5　增大接收窗能多得到多少独立信息。** 若物理接收面上 $g(r)=\exp[-|r|^2/(2\ell^2)]$，把正方形接收窗边长从很大的 $L$ 变为 $2L$，求对比度平方的首项变化，并说明为什么像素数本身不出现在答案中。

</div>

[查看习题解答](SOLUTIONS.md#第三十一章)
