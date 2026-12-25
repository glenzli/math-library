# 第一百七十七章　各向异性模型的加权 Bergman 度量

上一章利用 Minkowski 范数得到弱拟凸模型在法向轴线上的 Carathéodory 与 Kobayashi 无穷小量。这一度量通常不是 Hermitian 二次型，但由同一域的 Bergman 核得到的度量却总以二阶 Hermitian 形式表达。要比较它们，需要从上一章广义有界椭球的中心求得核对角的二阶导数，而不仅仅是核对角在轴线上的函数值。本章以角向正交、单项式范数和带权 Cayley 变换完成精确计算，再说明这两种不同结构的度量如何在法向和不同切向上产生同阶的增长速度。

## 177.1　原点的加权 Bergman 密度与二阶形式

仍取第 175 章的广义椭球 $E=E_{\mathbf m}$、权重 $\delta_E^\alpha dV$，其中 $\delta_E=1-|\eta|^2-\sum_j|\zeta_j|^{2m_j}$、$\alpha>-1$。令 $K^E_\alpha(x,y)$ 是再生核，定义加权 Bergman Hermitian 平方范数

$$
          g^E_{\alpha,x}(v)
             =\partial_s\partial_{\bar s}
                         \log K^E_\alpha(x+sv,x+sv)\big|_{s=0}.
\tag{177.1}
$$

由于在每个紧内部集内权重有严格正下界，局部均值与 Cauchy 估计给函数值及各阶导数的连续性，在此处的核及其局部微分公式均可使用第 90.1 节 Hilbert 空间的计算（只更改归一化所用的权重测度）。在原点还有特别简单的结构：完全 Reinhardt 域、径向权重使不同多重指标的单项式相互正交，并且标准单项式构成完备正交基。这由各固定可取坐标模长上 Taylor 展开的角向 Parseval 等式再作径向积分给出，与第 154 章证明完备性的方式相同。

因此设 $x=(\zeta,\eta)$，在原点附近核对角展开为

$$
 K^E_\alpha(x,x)=
  \frac1{\|1\|_\alpha^2}+\sum_{j=1}^d
            \frac{|\zeta_j|^2}{\|\zeta_j\|_\alpha^2}
              +\frac{|\eta|^2}{\|\eta\|_\alpha^2}
              +O(|x|^4).
\tag{177.2}
$$

这里四阶尾项可由局部绝对收敛的核级数控制：对足够小的固定多圆盘半径，核对角级数系数非负且在较大内点有限，将总次数至少二的各项缩小半径时统一提出四次因子。所以是一致的 $O(|x|^4)$。原点没有一次项，二次项也没有混合项，因此取对数并作复混合导数得到

$$
 g^E_{\alpha,0}(v,u)
     =\sum_{j=1}^d\frac{\|1\|_\alpha^2}{\|\zeta_j\|_\alpha^2}|v_j|^2
                   +\frac{\|1\|_\alpha^2}{\|\eta\|_\alpha^2}|u|^2 ,
\tag{177.3}
$$

其中 $v=(v_1,\ldots,v_d)$ 对应切坐标方向，$u$ 对应最后一个坐标方向。该公式也可由第 90.1 节导数泛函的极值直接得到，但这里核展开使权重和对角系数一目了然。

## 177.2　从 Dirichlet 体积得到系数

令 $\sigma=\sum_j 1/m_j$、$p=2+\alpha+\sigma$ 如第 175 章。对任意切向多重指标 $\nu=(\nu_1,\ldots,\nu_d)$、最后坐标指数 $b\ge0$（均为非负整数），用相同的变量替换 $u_j=|\zeta_j|^{2m_j},r=|\eta|^2$，得到

$$
 \|\zeta^\nu\eta^b\|_\alpha^2
 =\frac{\pi^{d+1}\Gamma(\alpha+1)\Gamma(b+1)}
        {\prod_j m_j}\,
   \frac{\prod_j\Gamma((\nu_j+1)/m_j)}
        {\Gamma\big(p+b+\sum_j\nu_j/m_j\big)} .
\tag{177.4}
$$

证明是逐个径向积分产生 $(\pi/m_j)u_j^{(\nu_j+1)/m_j-1}du_j$，最后坐标产生 $\pi r^bdr$，额外权重 $(1-r-\sum_j u_j)^\alpha$ 给余量参数 $\alpha+1$。每个参数严格正，故逐次 Beta 积分得到 Gamma 乘积与所有参数之和作分母。这是 (175.12) 的带单项式推广。

特别，对第 $j$ 个切向系数，由 (177.4)，

$$
  \frac{\|\zeta_j\|_\alpha^2}{\|1\|_\alpha^2}
       =\frac{\Gamma(2/m_j)}{\Gamma(1/m_j)}
                           \frac{\Gamma(p)}{\Gamma(p+1/m_j)}.
$$

对最后一个坐标，由 $\Gamma(2)=1$、$\Gamma(p+1)=p\Gamma(p)$，

$$
                  \frac{\|\eta\|_\alpha^2}{\|1\|_\alpha^2}=\frac1p .
$$

记

$$
            \lambda_j=
              \frac{\Gamma(1/m_j)\Gamma(p+1/m_j)}
                   {\Gamma(2/m_j)\Gamma(p)}>0 .
\tag{177.5}
$$

于是中心的精确度量为

$$
                    g^E_{\alpha,0}(v,u)
                       =\sum_j\lambda_j|v_j|^2+p|u|^2 .
\tag{177.6}
$$

当每个 $m_j=1$ 时，$\lambda_j=p$，得到所有复坐标方向相同的加权球中心 Bergman 度量，这与第 154 章加权球核的对数二阶导数一致。

## 177.3　带权 Jacobian 变换下的度量

对源域 $S=S_{\mathbf m}$ 使用相同的加权 Bergman 度量定义，权重为 $R^\alpha$。第 175 章构造了到 $E$ 的双全纯映射 $C$ 和处处无零的全纯乘子 $\chi$，以及满射等距 $U f=\chi f\circ C$。由点评价极值，对于每个 $x\in S$，

$$
                   K^S_\alpha(x,x)=|\chi(x)|^2 K^E_\alpha(C(x),C(x)).
\tag{177.7}
$$

因为 $\chi$ 全纯无零，$\log|\chi|^2$ 局部为全纯对数乘二的实部，故 $\partial\bar\partial\log|\chi|^2=0$。利用全纯映射的混合微分链式法则，对 (177.7) 取对数及二阶混合导数给出

$$
                   g^S_{\alpha,x}(v)
                     =g^E_{\alpha,C(x)}(C'(x)v).
\tag{177.8}
$$

同样，第 175 章的膨胀 $D_s$ 通过常数的全纯乘子 $s^{p/2}$ 是加权 Bergman 空间满射等距，所以相应的加权度量在这个自同构下不变：

$$
                    g^S_{\alpha,x}(v)
                     =g^S_{\alpha,D_s(x)}(D'_s(x)v).
\tag{177.9}
$$

这些变换公式没有断言任意两个带任意权重的双全纯域之间的加权度量都不变；它们使用了上述满射等距、且等距乘子是全纯无零这两个额外事实。

**定理 177.1。** 对 $P_t=(0,it)$、$t>0$，任意全纯切向量 $(v,u)\in\mathbb C^d\times\mathbb C$，$S_{\mathbf m}$ 上以 $R^\alpha$ 为权重的 Bergman Hermitian 平方范数为

$$
 \boxed{g^S_{\alpha,P_t}(v,u)=
            \sum_{j=1}^d\lambda_j t^{-1/m_j}|v_j|^2
                                  +\frac p{4t^2}|u|^2.}
\tag{177.10}
$$

**证明。** 先用 (177.9) 中 $s=1/t$，将 $P_t$ 送到 $P_1=(0,i)$，切坐标方向微分乘 $t^{-1/(2m_j)}$、法向微分乘 $t^{-1}$。再由 (177.8) 用 $C$ 将 $P_1$ 送到 $E$ 中心；(175.6) 在 $P_1$ 的各切坐标导数模长为 $1$，法向导数模长为 $1/2$，且此点导数无混合项。因此 (177.6) 各切坐标系数乘 $t^{-1/m_j}$，法向系数乘 $(2t)^{-2}$，正得到 (177.10)，证毕。

该公式是精确的联合向量二次型，而不是只给单方向的上下估计。特别地，直接对 (175.13) 的核轴线值求 $w$ 的复二阶导数可验证法向系数，但单凭那条轴线值不足以确定全部切方向的 $\lambda_j$；这正是需要 (177.4) 的原因。

## 177.4　与内蕴 Minkowski 范数的比较

在同一点 $P_t$，将变换后的向量记为 $\widetilde v_j=t^{-1/(2m_j)}v_j$、$\widetilde u=u/(2t)$。第 176 章给

$$
 \kappa_S(P_t;v,u)=\gamma_S(P_t;v,u)=\mu_E(\widetilde v,\widetilde u),
 \qquad
 \sqrt{g^S_{\alpha,P_t}(v,u)}=
             \sqrt{\sum_j\lambda_j|\widetilde v_j|^2+p|\widetilde u|^2}.
$$

由于 $E$ 有界平衡凸且含原点，其 Minkowski 范数由 (176.2) 与欧氏范数等价；又 $\lambda_j,p$ 均为固定正实数，所以存在只依赖各 $m_j$ 和 $\alpha$ 的常数 $0<A\le B<\infty$，使

$$
 A\kappa_S(P_t;v,u)\le\sqrt{g^S_{\alpha,P_t}(v,u)}
                         \le B\kappa_S(P_t;v,u).
\tag{177.11}
$$

这些常数不依赖高度 $t$ 或切向量，但未宣称任意非齐次域的一般内蕴度量都有同样的比较。特别在本模型法向方向，长度分别为 $|u|/(2t)$ 和 $\sqrt p\,|u|/(2t)$；在纯切向第 $j$ 个方向，长度分别为 $t^{-1/(2m_j)}|v_j|$ 和 $\sqrt{\lambda_j}t^{-1/(2m_j)}|v_j|$。因而两种度量在每个基本方向共享同样的幂指数，却可能有不同的常数及不同的组合范数。

例如 $d=1,m_1=2,\alpha=0$ 时，$p=5/2$、$\sigma=1/2$，由 $\Gamma(1/2)=\sqrt\pi$、$\Gamma(3)=2$、$\Gamma(5/2)=3\sqrt\pi/4$，得 $\lambda_1=8/3$。所以

$$
                  g^S_{0,P_t}(v,u)=\frac83 t^{-1/2}|v|^2
                                           +\frac5{8t^2}|u|^2 .
$$

而 Kobayashi–Royden 范数需要由二次与四次项共同解出的 Minkowski 根方程。这说明“幂律一致”和“两度量完全相同”是两个不同层次的陈述。

## 习题

<div data-mb-exercise="ch177-ex01">

**练习 177.1。** 从广义椭球的角向单项式正交出发，推导核对角在原点的二阶展开 (177.2)，并得到 (177.3)。

</div>

<div data-mb-exercise="ch177-ex02">

**练习 177.2。** 利用径向变量代换和 Dirichlet 积分，分别求 $\|\zeta_j\|_\alpha^2/\|1\|_\alpha^2$ 与 $\|\eta\|_\alpha^2/\|1\|_\alpha^2$，核对 (177.6)。

</div>

<div data-mb-exercise="ch177-ex03">

**练习 177.3。** 对 $d=1,m_1=2,\alpha=0$，直接积分求 $\|1\|^2,\|\zeta_1\|^2,\|\eta\|^2$ 在目标椭球上的值，并比较与 (177.6) 的系数。

</div>

<div data-mb-exercise="ch177-ex04">

**练习 177.4。** 令全部 $m_j=1$。用 (177.10) 求相应标准 Siegel 上半域的轴线 Bergman Hermitian 平方范数，说明在法向和切向上它与 Kobayashi–Royden 无穷小量的比例。

</div>

<div data-mb-exercise="ch177-ex05">

**练习 177.5。** 解释为什么 (177.7) 取对数时产生的附加项不改变 Bergman 度量；若乘子只是光滑非零函数而不是全纯函数，这一步是否仍必然成立？

</div>

[本章习题解答](SOLUTIONS.md#第一百七十七章)
