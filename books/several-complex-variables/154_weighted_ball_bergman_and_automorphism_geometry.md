# 第一百五十四章　球的加权 Bergman 核与自同构小球几何

Siegel 上半域上的加权核反映边界高度的幂律。在单位球上，同一个现象表现为到球面的剩余距离 $1-|z|^2$ 的幂律。为了进一步研究全纯函数在测度上的平方积分，本章先由正交单项式精确计算球的加权 Bergman 核，再用球自同构构造伪双曲小球并证明它们的体积估计与局部平均控制。

## 154.1　径向权重、正交单项式与范数

取单位球 $\mathbb B^n$，$n\ge1$，固定 $\alpha>-1$，记
$$
                \delta(z)=1-|z|^2,\qquad
                dV_\alpha(z)=\delta(z)^\alpha dV(z),\qquad
                p=n+1+\alpha .
$$
令 $A^2_\alpha(\mathbb B^n)$ 为在该测度下平方可积的全纯函数空间；测度未作概率归一化。因为权重在任一紧内部小球中有正下界，由次调和平均不等式可控制点评价及局部一致范数，从而全纯平方可积函数是 $L^2(dV_\alpha)$ 的闭子空间，因而为 Hilbert 空间。

对多重指标 $\nu=(\nu_1,\ldots,\nu_n)\in\mathbb Z_{\ge0}^n$，记 $|\nu|=\sum_j\nu_j,\ \nu!=\prod_j\nu_j!$。单项式 $z^\nu$ 的角向积分相互正交。令 $t_j=|z_j|^2$，则
$$
 \begin{aligned}
       \|z^\nu\|_\alpha^2
          &=\pi^n\int_{\substack{t_j\ge0\\\sum_jt_j<1}}
                        \prod_j t_j^{\nu_j}\,(1-\sum_jt_j)^\alpha\,dt\\
          &=\frac{\pi^n\nu!\,\Gamma(\alpha+1)}
                                {\Gamma(n+|\nu|+\alpha+1)} .
 \end{aligned}
\tag{154.1}
$$
第二式可逐变量用 Beta 积分得到：先令最后变量为可用余量 $1-\sum_{j<n}t_j$ 的倍数，得到一维 Beta 因子，再对余下的单纯形递推；每一中间 Gamma 分母与下一项的 Gamma 分子抵消，最终得到上述式子。

单项式还是完全正交族。具体地，若全纯 $f=\sum_\nu a_\nu z^\nu$，在每组满足 $\sum_jt_j<1$ 的固定模长上，角向 Taylor 展开绝对一致收敛（可在稍大模长的多圆盘内取 Cauchy 估计），角向平均的 Parseval 给 $|f|^2$ 积分的系数平方和。对所有允许的模长积分，由 Tonelli 得 $\|f\|_\alpha^2=\sum_\nu |a_\nu|^2\|z^\nu\|_\alpha^2$，故按总次数截断的多项式在该范数下趋于 $f$。

## 154.2　精确再生核及评价极值

由 (154.1) 的范数及完全性，
$$
                 K_\alpha(z,w)=\sum_\nu
                            \frac{z^\nu\bar w^\nu}{\|z^\nu\|_\alpha^2}.
$$
用多项式定理合并同一次数 $k=|\nu|$，再利用二项式级数
$\sum_{k\ge0}\Gamma(p+k)t^k/(\Gamma(p)k!)=(1-t)^{-p}$，得到
$$
                K_\alpha(z,w)=c_\alpha
                                 (1-\langle z,w\rangle)^{-p},\qquad
                c_\alpha=\frac{\Gamma(p)}{\pi^n\Gamma(\alpha+1)}.
\tag{154.2}
$$
这里内积对第一变量线性，并且 $|\langle z,w\rangle|<1$，故幂函数用在单位圆盘内的二项式分支，不存在歧义。级数在紧内部点对上一致绝对收敛；例如 Cauchy–Schwarz 与对角级数的有限性给绝对收敛，而且在紧集上对角值统一有界。正交展开和点评价连续性证明它是再生核。

观察其对角值和归一化核向量：
$$
                  K_\alpha(a,a)=c_\alpha\delta(a)^{-p},\qquad
         k_a(z)=\frac{K_\alpha(z,a)}{\sqrt{K_\alpha(a,a)}}
                 =\sqrt{c_\alpha}\,\delta(a)^{p/2}
                                       (1-\langle z,a\rangle)^{-p}.
\tag{154.3}
$$
由再生性，$\|k_a\|_\alpha=1$。对任意 $f$，点评价满足 $|f(a)|^2\le K_\alpha(a,a)\|f\|_\alpha^2$，且取 $k_a$ 达到等号。这一精确极值将在测度嵌入的必要性证明中使用。

## 154.3　伪双曲小球及加权体积

沿用第 18 章单位球自同构 $\Phi_a$，它是把 $a$ 送到零的双全纯对合。固定 $0<r<1$，定义伪双曲小球
$$
                      D(a,r)=\{z:|\Phi_a(z)|<r\}=\Phi_a(r\mathbb B^n).
$$
由第 18 章的恒等式
$$
                    \delta(\Phi_a(u))=
                              \frac{\delta(a)\delta(u)}{|1-\langle u,a\rangle|^2}.
\tag{154.4}
$$
还需其体积变换。用酉变换令 $a=(r_a,0,\ldots,0)$，实 $r_a=|a|$，则第一坐标为 $(r_a-u_1)/(1-r_a u_1)$，其余为 $-\sqrt{\delta(a)}u_j/(1-r_a u_1)$。微分矩阵按此分块为下三角，对角导数分别为 $-\delta(a)/(1-r_a u_1)^2$ 及 $-\sqrt{\delta(a)}/(1-r_a u_1)$。故
$$
                      |\det_{\mathbb C}D\Phi_a(u)|^2
                                =\frac{\delta(a)^{n+1}}
                                             {|1-\langle u,a\rangle|^{2n+2}}.
$$
加权体积变换由 (154.4) 及实 Jacobian 等于复行列式模平方给出：
$$
                        dV_\alpha(\Phi_a(u))
                                  =\frac{\delta(a)^p}{|1-\langle u,a\rangle|^{2p}}
                                               dV_\alpha(u).
\tag{154.5}
$$
当 $|u|<r$，$1-r\le|1-\langle u,a\rangle|\le1+r$，且 $1-r^2<\delta(u)\le1$。因此对 $z\in D(a,r)$，
$$
       V_\alpha(D(a,r))\asymp\delta(a)^p,\qquad
                           \delta(z)\asymp\delta(a).
\tag{154.6}
$$
此处 $\asymp$ 表示商的上下界为依赖 $n,\alpha,r$ 但与中心 $a$ 无关的严格正常数。第一个结论直接积分 (154.5)，固定 $r$ 的中心小球有正且有限的加权体积；第二个来自 (154.4)。再由对合的显式公式可得 $1-\langle\Phi_a(u),a\rangle=\delta(a)/(1-\langle u,a\rangle)$，故对同一小球内的 $z$，
$$
                             |1-\langle z,a\rangle|\asymp\delta(a).
\tag{154.7}
$$
最后 $z\in D(a,r)$ 当且仅当 $a\in D(z,r)$：由 (154.4) 形式的对称恒等式 $1-|\Phi_a(z)|^2=\delta(a)\delta(z)/|1-\langle z,a\rangle|^2$，两边中心和变量互换时读数相同。

## 154.4　自同构作用与局部平均不等式

对于全纯函数 $f$ 定义
$$
                         (U_a f)(u)=\frac{\delta(a)^{p/2}}
                                                 {(1-\langle u,a\rangle)^p}
                                           f(\Phi_a(u)).
\tag{154.8}
$$
因 $\Phi_a$ 双全纯及 (154.5)，$U_a$ 保持整个 $A^2_\alpha$ 范数，局部积分也准确转换：
$$
                  \int_{|u|<r}|U_af(u)|^2 dV_\alpha(u)
                            =\int_{D(a,r)}|f(z)|^2 dV_\alpha(z).
$$
根据第 154.3 节的分母恒等式，$U_a^2$ 的乘子为 $1$（所有分母在右半平面取全纯对数，对合乘积常值可在 $u=0$ 核对相位），故实际上为酉同构。

在中心小球上对全纯函数 $U_af$ 的平方范数作普通次调和平均不等式，并利用 $|u|<r$ 上权重 $\delta(u)^\alpha$ 有一个正下界，得到
$$
                 |U_af(0)|^2\le C\int_{|u|<r}|U_af(u)|^2dV_\alpha(u).
$$
由于 $U_af(0)=\delta(a)^{p/2}f(a)$（$\Phi_a(0)=a$），故
$$
                         |f(a)|^2\le C\delta(a)^{-p}
                                      \int_{D(a,r)}|f(z)|^2dV_\alpha(z).
\tag{154.9}
$$
该常数与 $a$ 统一无关。相比普通 Euclidean 小球平均，这个小球自适应边界几何的各向异性；下一章将用它处理任意正测度上的积分控制。

## 习题

<div data-mb-exercise="ch154-ex01">

**练习 154.1。** 在 $n=1,\alpha=1$ 时直接用极坐标计算 $\|z^k\|_\alpha^2$，并由单项式求和重建 (154.2) 的核。

</div>

<div data-mb-exercise="ch154-ex02">

**练习 154.2。** 对 $n=2,\alpha=2$，求总加权体积 $V_\alpha(\mathbb B^2)$、核常数 $c_\alpha$ 及对角指数，核对 $c_\alpha=1/V_\alpha(\mathbb B^2)$。

</div>

<div data-mb-exercise="ch154-ex03">

**练习 154.3。** 令 $a=(r_a,0,\ldots,0)$，从显式自同构矩阵计算复 Jacobian 模平方，并推导 (154.5)。

</div>

<div data-mb-exercise="ch154-ex04">

**练习 154.4。** 固定 $0<r<1$。证明 $z\in D(a,r)$ 时
$$
                      \frac{\delta(a)}{1+r}\le
                             |1-\langle z,a\rangle|\le
                                  \frac{\delta(a)}{1-r}
$$
及
$$
                       |k_a(z)|^2\ge c_\alpha(1-r)^{2p}\delta(a)^{-p}.
$$

</div>

<div data-mb-exercise="ch154-ex05">

**练习 154.5。** 利用 (154.5) 证明 (154.8) 保持 $A^2_\alpha$ 范数，并说明局部平均估计 (154.9) 的常数为何与小球中心无关。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十四章)
