# 第二十八章　把晶格各层邻点按 Gaussian 权相加，为什么倒格能换过来计算

第二十二至二十五章从晶格最短位移与 Voronoi 胞理解格点几何。除了单独考察最近邻、覆盖距离或二阶矩，也可同时把全部格点按距离赋予一个平滑衰减的权重。这类无穷和与倒格有精确的 Poisson 对偶：当 Gaussian 很宽、实空间需累计许多格点时，倒空间的对应 Gaussian 却很窄。它还直接等于平坦环面的热迹，为下一章几个典型立方格的比较提供统一工具。

## 28.1　晶格与倒格的 Gaussian 和

固定整数 $d\ge1$，令 $\Lambda=M\mathbb Z^d$，其中 $M$ 为实可逆矩阵。基本胞体积 $V=|\det M|>0$，按前文的周期数约定定义倒格 $\Lambda^*=M^{-\mathsf T}\mathbb Z^d$，其基本胞体积为 $1/V$。对 $t>0$ 定义
$$
 \Theta_\Lambda(t)=\sum_{v\in\Lambda}e^{-\pi t|v|^2},\qquad
 F_{\Lambda,t}(x)=\sum_{v\in\Lambda}e^{-\pi t|x+v|^2}.
 \tag{28.1}
$$
$x$ 是欧氏位置，$t$ 的量纲为长度的平方倒数；若使用归一化格长则可视为无量纲。$F$ 是 $\Lambda$ 周期函数，且 $F_{\Lambda,t}(0)=\Theta_\Lambda(t)$。

这些和绝对收敛。事实上存在 $s>0$ 使 $|Mm|\ge s|m|$，因此对 $x$ 在任一有界集内，$|x+Mm|\ge s|m|-C$。当 $|m|$ 足够大时可使用 $\frac s2|m|$ 下界。任意固定阶的 $x$ 导数只是多项式因子乘 Gaussian，任意固定阶的 $t$ 导数也如此；对 $t$ 在正的紧区间，导数尾项可被绝对可和的多项式乘 $e^{-c|m|^2}$ 一致控制。故 (28.1) 可在这些范围内逐项微分。

**定理 28.1（晶格 Gaussian Poisson 恒等式）。** 对 $t>0$、
$x\in\mathbb R^d$，
$$
 F_{\Lambda,t}(x)=\frac{t^{-d/2}}{V}
       \sum_{w\in\Lambda^*}e^{-\pi|w|^2/t}e^{2\pi i w\cdot x}.
 \tag{28.2}
$$
特别地，
$$
 \Theta_\Lambda(t)=\frac{t^{-d/2}}{V}\Theta_{\Lambda^*}(1/t).
 \tag{28.3}
$$

**证明。** 取一个半开基本平行多面体 $C=M[0,1)^d$。$\mathbb R^d$ 几乎处处由 $C+v$、$v\in\Lambda$ 无重铺砌。周期函数的 Fourier 系数用归一化体积 $dx/V$ 计算。由绝对收敛及倒格配对 $e^{2\pi i w\cdot v}=1$，
$$
 \begin{aligned}
 \widehat F(w)&=\frac1V\int_C\sum_{v\in\Lambda}
              e^{-\pi t|x+v|^2}e^{-2\pi i w\cdot x}dx\\
 &=\frac1V\int_{\mathbb R^d}e^{-\pi t|y|^2}e^{-2\pi i w\cdot y}dy
 =\frac{t^{-d/2}}V e^{-\pi|w|^2/t}.
 \end{aligned}
$$
最后一式是一维 Gaussian Fourier 积分逐坐标相乘；一维可以对频率求导结合分部积分得 $\widehat g'(\xi)=-(2\pi/t)\xi\widehat g(\xi)$，初值 $\widehat g(0)=t^{-1/2}$ 即确定。倒格系数也绝对可和，因此 Fourier 级数一致收敛；它与 $F$ 的 Fourier 系数一致，由环面 Fourier 基的完备性在 $L^2$ 相等，连续性保证逐点相等。令 $x=0$ 得 (28.3)。证毕。

注意 $V$ 不是常规胞中人为选择的一个体积，而是每点对应的基本胞体积。若遗漏 $V$，会使不同嵌套格的主项系数出错。若使用倒格角波数 $\xi=2\pi w$，则指数应为 $-|\xi|^2/(4\pi t)$，指数中的 $2\pi$ 约定也必须随之变化。

## 28.2　周期 Gaussian 的最大值只在格点处达到

**推论 28.2（对称极值与非退化 Hessian）。** 固定 $t>0$，$F_{\Lambda,t}(x)\le F_{\Lambda,t}(0)$，且等号恰在 $x\in\Lambda$。在每个格点处 Hessian 严格负定。

**证明。** 倒格关于取反不变，(28.2) 的虚部相消，因此
$$
 F_{\Lambda,t}(0)-F_{\Lambda,t}(x)=\frac{t^{-d/2}}V
     \sum_{w\in\Lambda^*} e^{-\pi|w|^2/t}(1-\cos(2\pi w\cdot x)).
$$
各项非负且权严格正。若和为零，则每个 $w$ 的内积 $w\cdot x$ 取整数，故 $x\in(\Lambda^*)^*=\Lambda$；反向由周期性显然。格点的 Hessian 与原点相同，且
$$
 \nabla^2 F_{\Lambda,t}(0)=-\frac{4\pi^2t^{-d/2}}V
             \sum_{w\in\Lambda^*}e^{-\pi|w|^2/t}ww^{\mathsf T}.
 \tag{28.4}
$$
对任意非零方向 $v$，因为倒格张成全空间，至少存在 $w$ 使 $v\cdot w\ne0$。故 Hessian 二次型严格负，得到结论。证毕。

这不是单个 Gaussian 的峰位置的简单叠加：每个原格点的峰周围还叠加了其余 Gaussian。倒格系数的正性同时提供全局唯一性（模平移）和局部非退化性。

## 28.3　平坦环面的热核与热迹

在 $\mathbb R^d/\Lambda$ 上考虑抽象的单位扩散热方程。对热时间 $s>0$，令
$$
 h_s(x)=\frac1{(4\pi s)^{d/2}}\sum_{v\in\Lambda}
                   e^{-|x+v|^2/(4s)}.
 \tag{28.5}
$$
这是实空间自由热核的周期化。由 (28.2) 取 $t=1/(4\pi s)$，精确得到
$$
 h_s(x)=V^{-1}\sum_{w\in\Lambda^*}
               e^{-4\pi^2s|w|^2} e^{2\pi iw\cdot x}.
 \tag{28.6}
$$
每个 Fourier 模对应非负的 $-\Delta$ 特征值 $4\pi^2|w|^2$。积分在一个基本胞上给 $\int_C h_s(x)dx=1$。若 $f\in L^2(C)$ 为周期初值，则
$$
 (H_s f)(x)=\int_C h_s(x-y)f(y)dy
$$
的各 Fourier 系数为 $e^{-4\pi^2s|w|^2}\widehat f(w)$。这些系数随 $s\downarrow0$ 逐点趋于初值系数且乘子绝对值不超过一。由 Parseval 与支配收敛，$H_s f$ 在 $L^2$ 收敛至 $f$；又对 $s>0$ 可逐项微分，故得到环面热半群。傅里叶特征值绝对可和，因此 $H_s$ 的迹为
$$
 \operatorname{tr}H_s=\sum_{w\in\Lambda^*}e^{-4\pi^2s|w|^2}
     =\Theta_{\Lambda^*}(4\pi s)
     =\frac V{(4\pi s)^{d/2}}\Theta_\Lambda(1/(4\pi s)).
 \tag{28.7}
$$
它也等于对角热核积分 $\int_C h_s(0)dx=V h_s(0)$。

## 28.4　短时和长时的第一层误差

设 $\lambda_1$ 为 $\Lambda$ 最短非零位移的平方长度，$\lambda_2>\lambda_1$ 为第二个不同的非零平方长度；因为晶格离散且满秩，每个有界球含有限格点，这两个数存在。令 $m_1$ 为第一层点数。

**命题 28.3（Gaussian 和的近邻领先项）。** 固定格 $\Lambda$，当 $t\to\infty$，
$$
 \Theta_\Lambda(t)=1+m_1e^{-\pi\lambda_1t}
                       +O(e^{-\pi\lambda_2t}).
 \tag{28.8}
$$
当 $t\downarrow0$，若倒格第一、第二层平方长度为 $\lambda^*_1,\lambda^*_2$、第一层点数为 $m^*_1$，则
$$
 \Theta_\Lambda(t)=\frac{t^{-d/2}}V
 \left[1+m_1^*e^{-\pi\lambda_1^*/t}
                      +O(e^{-\pi\lambda_2^*/t})\right].
 \tag{28.9}
$$

**证明。** 把原点和第一层从和中分开，当 $t\ge1$，其余项和有上界
$$
 e^{-\pi\lambda_2(t-1)}
      \sum_{|v|^2\ge\lambda_2}e^{-\pi|v|^2},
$$
最后的和收敛且固定。因此得到 (28.8)。对倒格使用同一定理并代入 (28.3)，即得 (28.9)。证毕。

由 (28.7) 可见热短时极限的主项为 $V/(4\pi s)^{d/2}$，误差由**实空间**最短格位移的指数项控制。热长时只留下零频模式，加上由**倒格**最短非零位移确定的指数衰减。它们分别反映拓扑周期和谱隙，不是两个独立近似。

## 习题

<div data-mb-exercise="ch28-ex01">

**练习 28.1。** 对 $\Lambda=a\mathbb Z$ 证明一维 Gaussian 求和对偶，并验证热迹短时的首个指数修正。

</div>

<div data-mb-exercise="ch28-ex02">

**练习 28.2。** 将 $\Lambda$ 缩放为 $r\Lambda$，$r>0$，求 $\Theta_{r\Lambda}(t)$、基本胞体积和倒格。核对 (28.3) 与缩放的相容性。

</div>

<div data-mb-exercise="ch28-ex03">

**练习 28.3。** 对正交矩形格 $\Lambda=a_1\mathbb Z\oplus\cdots\oplus a_d\mathbb Z$，将 $\Theta_\Lambda(t)$ 写为一维级数的乘积，并求第一层的平方长度及点数。

</div>

<div data-mb-exercise="ch28-ex04">

**练习 28.4。** 若晶格在坐标符号变换及所有坐标置换下不变，证明周期 Gaussian 在原点的 Hessian 是严格负的标量乘单位阵，并用倒格和表达该标量。

</div>

<div data-mb-exercise="ch28-ex05">

**练习 28.5。** 在 $d$ 维单位正方格 $\mathbb Z^d$ 上，由对偶恒等式证明 $\Theta'(1)=-d\Theta(1)/4$。解释这一等式的几何前提。

</div>
