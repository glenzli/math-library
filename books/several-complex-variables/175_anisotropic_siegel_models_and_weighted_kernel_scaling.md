# 第一百七十五章　各向异性 Siegel 模型与加权 Bergman 核的精确幂律

上一章考察了按不同指数退化的拟凸边界模型，其法向高度变化会诱导各个切方向不同的缩放速度。在第 153 章中，所有切方向具有相同的二次曲率，因而标准 Siegel 上半域的 Bergman 核可由 Fourier–Fock 方法精确计算。本章将多项式弱拟凸模型中的各向异性尺度转化为核的对角幂律：先借助膨胀给出指数，再构造一个广义 Cayley 映射到有界椭球模型，得到精确常数。整个计算保持未归一化体积测度，不把不同权重约定下的常数混在一起。

## 175.1　高度、权重与膨胀

固定 $d\ge1$ 和整数 $m_j\ge1$、$1\le j\le d$，令

$$
 \begin{aligned}
 S_{\mathbf m}&=\{(z,w)\in\mathbb C^d\times\mathbb C:
                    \operatorname{Im}w>P(z)\},\\
 P(z)&=\sum_j|z_j|^{2m_j},\qquad R(z,w)=\operatorname{Im}w-P(z)>0 .
 \end{aligned}
\tag{175.1}
$$

取权重 $\alpha>-1$，定义 $A^2_\alpha(S_{\mathbf m})$ 使用测度 $R^\alpha dV(z,w)$。同第 12 章，在任何内部小球上权重有正的上下界，次调和均值不等式给点评价连续，且全纯平方可积子空间闭，因此有再生核 $K^{S}_{\alpha}$。写

$$
                 \sigma=\sum_{j=1}^d\frac1{m_j},\qquad
                 p=2+\alpha+\sigma.
\tag{175.2}
$$

对 $s>0$，考虑膨胀

$$
       D_s(z,w)=(s^{1/(2m_1)}z_1,\ldots,s^{1/(2m_d)}z_d,sw).
\tag{175.3}
$$

它为 $S_{\mathbf m}$ 的双全纯自同构（逆为 $D_{1/s}$），且 $R(D_s)=sR$。复 Jacobian 行列式为实正数 $s^{1+\sigma/2}$，故带权体积缩放为

$$
                         dV_\alpha(D_s(z,w))=s^p\,dV_\alpha(z,w).
\tag{175.4}
$$

于是算子 $U_s f=s^{p/2}f\circ D_s$ 为原 Bergman 空间上的满射等距（逆为 $U_{1/s}$）。利用核对角的点评价范数表示

$$
                 K_\alpha^S(x,x)=\sup_{\|f\|_\alpha\le1}|f(x)|^2,
$$

将 $\|f\|\le1$ 的集合经 $U_s$ 代换，得 $K_\alpha^S(x,x)=s^p K_\alpha^S(D_s x,D_s x)$。取 $x=(0,i)$，遂得对所有 $t>0$ 的精确幂律

$$
                 K_\alpha^S((0,it),(0,it))
                        =t^{-p} K_\alpha^S((0,i),(0,i)).
\tag{175.5}
$$

常数方向不变而指数反映了全部 $m_j$，并非仅取决于最大者。

## 175.2　广义 Cayley 映射

为了计算 (175.5) 的常数，定义有界域

$$
       E_{\mathbf m}=\{(\zeta,\eta)\in\mathbb C^d\times\mathbb C:
                     |\eta|^2+\sum_j|\zeta_j|^{2m_j}<1\},
 \qquad \delta_E=1-|\eta|^2-\sum_j|\zeta_j|^{2m_j}.
$$

考虑映射 $C:S_{\mathbf m}\to E_{\mathbf m}$：

$$
       \eta=\frac{w-i}{w+i},\qquad
       \zeta_j=\frac{2^{1/m_j}z_j}{(w+i)^{1/m_j}}
                    \quad(1\le j\le d).
\tag{175.6}
$$

因为 $\operatorname{Im}w>0$，$w+i$ 在上半平面内，取上半平面全纯对数以定义分数次幂。利用

$$
             1-|\eta|^2=\frac{4\operatorname{Im}w}{|w+i|^2},
       \qquad |\zeta_j|^{2m_j}=\frac{4|z_j|^{2m_j}}{|w+i|^2},
$$

得到

$$
                           \delta_E(C(z,w))
                                 =\frac{4R(z,w)}{|w+i|^2}>0 .
\tag{175.7}
$$

故映射确实落在目标域内。反过来，对任意 $(\zeta,\eta)\in E_{\mathbf m}$，有 $|\eta|<1$，令

$$
          w=i\frac{1+\eta}{1-\eta},
          \qquad z_j=2^{-1/m_j}(w+i)^{1/m_j}\zeta_j .
$$

$w$ 位于上半平面，于是所需分支和正向公式完全一致，从 (175.7) 的代数恒等式及 $\delta_E>0$ 反推 $R>0$，恰落在 $S_{\mathbf m}$。正逆公式互为反函数，故 $C$ 为双全纯映射。无须假设这些域边界之间的对应具有任何额外光滑性。

特别地 $C(0,i)=(0,0)$。复导数矩阵将前 $d$ 个 $\zeta_j$ 对 $z$ 的导数排列在对角，而 $\eta$ 只依赖 $w$，故 Jacobian 行列式为

$$
      J_C(z,w)=\left(\prod_j 2^{1/m_j}(w+i)^{-1/m_j}\right)
                              \frac{2i}{(w+i)^2}.
\tag{175.8}
$$

在 $(0,i)$，前一乘积各项模为一，最后一项模为 $1/2$，因而 $|J_C(0,i)|^2=1/4$。

## 175.3　带权等距与目标原点核

在目标域取权重 $\delta_E^\alpha dV$，其中 $\alpha>-1$ 与源域相同。由 (175.7)，

$$
 \delta_E(C(z,w))^\alpha |J_C(z,w)|^2
   =R(z,w)^\alpha
      \left|\left(\frac2{w+i}\right)^\alpha J_C(z,w)\right|^2 .
$$

右边的括号取同一个对数分支定义实幂 $\alpha$（允许负的非整数），是处处非零全纯函数。令

$$
       \chi(z,w)=\left(\frac2{w+i}\right)^\alpha J_C(z,w),
       \qquad Uf=\chi\, f\circ C .
\tag{175.9}
$$

利用实 Jacobian 等于复 Jacobian 模平方和体积变换，得到 $\|Uf\|_{A^2_\alpha(S)}=\|f\|_{A^2_\alpha(E)}$。该等距也是满射，因为双全纯逆与全纯无零乘子可定义逆规则 $(U^{-1}g)(y)=g(C^{-1}(y))/\chi(C^{-1}(y))$，同一体积变换验证它平方可积。因此再生核的对角评价极值给

$$
 K_\alpha^S((0,i),(0,i))
        =|\chi(0,i)|^2 K_\alpha^E((0,0),(0,0))
        =\frac14 K_\alpha^E(0,0).
\tag{175.10}
$$

最后一式利用 $|2/(i+i)|=1$，以及刚才求得的 $|J_C(0,i)|^2$，所以即使 $\alpha$ 为非整数也没有改变这一点的比例。

目标域是完全 Reinhardt 域，权重仅依赖于各坐标模长。任一 $A^2_\alpha(E)$ 中全纯函数 $f$，在几乎所有允许的模长 $\mathbf r$ 上，逐坐标作角平均，由多圆盘内的 Taylor 展开或多重 Cauchy 公式得到平均值恒等于 $f(0)$。具体地，若 $r_{d+1}^2+\sum_j r_j^{2m_j}<1$，则可略放大各半径而仍在域内，所以对应角向 Taylor 展开收敛，可逐项积分。由于加权体积有限（下节正实 Beta 积分将算出），$f$ 对该测度也可积，Fubini 给

$$
      \int_E f\,\delta_E^\alpha dV=f(0)\int_E\delta_E^\alpha dV .
$$

因而以常数 $1/\operatorname{Vol}_\alpha(E)$ 作为原点核向量，确实重现点评价。特别，

$$
                         K_\alpha^E(0,0)
                               =1/\operatorname{Vol}_\alpha(E).
\tag{175.11}
$$

这里 $\operatorname{Vol}_\alpha(E)$ 是目标域未归一化的加权体积。

## 175.4　加权体积与精确核常数

令 $u_j=|\zeta_j|^{2m_j}$、$v=|\eta|^2$。逐坐标极坐标积分，$\zeta_j$ 的径向测度为 $(\pi/m_j)u_j^{1/m_j-1}du_j$，$\eta$ 的为 $\pi dv$。所以

$$
 \operatorname{Vol}_\alpha(E)
 =\frac{\pi^{d+1}}{\prod_jm_j}
   \int_{\substack{u_j,v\ge0\\ \sum_j u_j+v<1}}
        \prod_j u_j^{1/m_j-1}(1-\sum_j u_j-v)^\alpha du\,dv .
$$

所有 Dirichlet 单纯形积分参数均为正：$1/m_j>0$，$v$ 的参数为 $1$，余量参数为 $\alpha+1>0$。逐次应用 Beta 积分（与第 154 章一样，每次用可用余量作尺度）得

$$
 \operatorname{Vol}_\alpha(E)=
    \frac{\pi^{d+1}\Gamma(\alpha+1)
                        \prod_{j=1}^d\Gamma(1+1/m_j)}
                           {\Gamma(2+\alpha+\sigma)} ,
\tag{175.12}
$$

其中使用了 $(1/m_j)\Gamma(1/m_j)=\Gamma(1+1/m_j)$。所以该体积有限且正。将 (175.12) 代入 (175.10)、(175.11)，再用 (175.5)，得到所需的精确公式

$$
 \boxed{
 K_\alpha^S((0,it),(0,it))
 =\frac{\Gamma(2+\alpha+\sigma)}
         {4\pi^{d+1}\Gamma(\alpha+1)\prod_j\Gamma(1+1/m_j)}
                t^{-(2+\alpha+\sigma)},\qquad t>0 .
 }
\tag{175.13}
$$

当每个 $m_j=1$ 时，$\sigma=d$ 且 $\Gamma(2)=1$，这正是第 153 章 (153.8) 在 $z=0$、高度 $t$ 的公式，说明两套规范一致。若 $d=1,m_1>1,\alpha=0$，用 $\Gamma(2+1/m_1)=(1+1/m_1)\Gamma(1+1/m_1)$ 可得 $K_0^S((0,it),(0,it))=(1+1/m_1)(4\pi^2)^{-1}t^{-2-1/m_1}$。对 $m_1=2$，其指数为 $5/2$ 而不是标准强拟凸模型的 $3$；这直接表现退化方向改变体积与平方可积极值之间的平衡。

这只是全局齐次模型的精确对角结果；对任意非齐次弱拟凸域，不能只由 D'Angelo 型值直接断定其 Bergman 核给同一个常数或甚至沿任意趋近方向有相同的幂律。

## 习题

<div data-mb-exercise="ch175-ex01">

**练习 175.1。** 从 (175.3) 直接计算复 Jacobian 和加权体积缩放，利用点评价极值推导 (175.5)。

</div>

<div data-mb-exercise="ch175-ex02">

**练习 175.2。** 对 (175.6) 验证 (175.7)，写出反函数并证明 $C(0,i)=0$ 与 $|J_C(0,i)|^2=1/4$。

</div>

<div data-mb-exercise="ch175-ex03">

**练习 175.3。** 在 $d=1$、$m_1=2$、$\alpha=0$ 时，直接作极坐标积分计算 $E_{\mathbf m}=\{|\eta|^2+|\zeta|^4<1\}$ 的体积，进而求源域在 $(0,it)$ 的无权核对角值。

</div>

<div data-mb-exercise="ch175-ex04">

**练习 175.4。** 对 $d=2,m_1=2,m_2=3,\alpha=1$，使用 (175.13) 给出核对角值的精确 Gamma 常数及幂指数。

</div>

<div data-mb-exercise="ch175-ex05">

**练习 175.5。** 比较 $(m_1,m_2)=(1,3)$ 与 $(2,3)$ 两种模型的无权核对角幂指数，并与第 174 章的 D'Angelo 型值作比较。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十五章)
