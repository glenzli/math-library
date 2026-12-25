# 第九十七章　约化体积从一出发，比较的尺度与歧义又在哪里

有了约化体积在整个闭流形上的单调性，我们还需要知道其初始标度。作用量的归一化使短时间观测越来越集中在基点的微小邻域，局部度量趋于 Euclidean，而 Gaussian 指数使远处的贡献快速消失。本章证明短时极限确为一，并核对抛物缩放的不变性，最后用平坦环面与正 Einstein 缩放模型把全局几何和边界时间效应分开。

## 97.1 短反向时间的作用量与普通平方距离相差多少

继续假设 $g(\tau)$ 是紧闭流形上的给定光滑反向 Ricci 流，且在 $\tau=0$ 度量正定光滑。令 $d_0=d_{g(0)}$。由度量在紧时空域上的光滑性，对充分小的 $0\le s\le\tau$，可取与 $\tau$ 无关的常数 $B>0$ 和 $A>0$ 使
$$
 (1-B\tau)g(0)\le g(s)\le(1+B\tau)g(0),\qquad |R(s)|\le A.
$$
例如将 $\partial_sg$ 在初始度量下的算子范数统一用 $B$ 控制，再沿时间积分。取 $\tau$ 足够小使 $1-B\tau\ge1/2$。将这些具体常数代入 (94.4)，有
$$
 \boxed{\left|\ell(q,\tau)-\frac{d_0(p,q)^2}{4\tau}\right|
                   \le\frac B4d_0(p,q)^2+\frac{A\tau}{3}.}
 \tag{97.1}
$$
这里右侧对固定远点未必趋于零，但对于按 $\sqrt\tau$ 缩放到基点附近的点，它会趋于零。这正是 Gaussian 核需要的精度：不必同时控制全部路径在整个远场上的精确误差。

## 97.2 短时归一化

取 $g(0)$ 的基点正常坐标 $y$，在某个充分小固定半径 $\delta>0$ 的法坐标球内有 $d_0(p,q)=|y|$，并让这一区域的闭包仍位于更大的法坐标图内。在图中用 $J(y,\tau)$ 表示 $g(\tau)$ 相对于坐标 Lebesgue 测度的体积密度。$J$ 光滑，且 $J(0,0)=1$，在该紧图与小时间范围内有统一有限上界。

对 (96.8) 中这一个球的积分作换元 $y=\sqrt\tau z$，得到
$$
 \int_{|z|<\delta/\sqrt\tau}(4\pi)^{-n/2}
  \exp\big(-\ell(\exp_p^{g(0)}(\sqrt\tau z),\tau)\big)
                      J(\sqrt\tau z,\tau)\,dz .
$$
每个固定 $z$ 在足够小时间进入此域，并由 (97.1) 得 $\ell(\exp_p^{g(0)}(\sqrt\tau z),\tau)\to|z|^2/4$。又同一式给出下界
$$
 \ell\ge(1-B\tau)|z|^2/4-A\tau/3\ge |z|^2/8-A\tau/3 .
$$
故当把被积函数在扩大定义域之外补零后，它由固定常数乘 $e^{-|z|^2/8}$ 支配。用支配收敛定理，球内积分趋于
$$
 (4\pi)^{-n/2}\int_{\mathbb R^n}e^{-|z|^2/4}dz=1.
$$
正常坐标球的补集上，$d_0(p,q)\ge\delta$，同样的 (94.4) 下界给
$$
 e^{-\ell(q,\tau)}\le e^{-\delta^2/(8\tau)+A\tau/3}.
$$
乘 $\tau^{-n/2}$ 以及有界的当时总容积后仍趋向零。因此
$$
 \boxed{\lim_{\tau\downarrow0}\widetilde V_p(\tau)=1.}
 \tag{97.2}
$$
结合第九十六章的全局单调性和核的正性，
$$
 0<\widetilde V_p(\tau)\le1
 \tag{97.3}
$$
对所有给定紧闭光滑反向流的正时间成立。这一上界不由某个特殊的曲率符号假设产生，也不需要预先知道最小作用量路径全局唯一。

## 97.3 抛物缩放下的量纲对齐

给定常数 $a>0$，定义另一支反向流
$$
 g^{(a)}(\tau')=a g(\tau'/a),\qquad 0\le\tau'\le aT .
$$
由于常数度量倍乘不改变协变 Ricci 张量，$\partial_{\tau'}g^{(a)}=2\operatorname{Ric}_{g^{(a)}}$，仍为反向 Ricci 流。对于原路径 $\gamma(s)$，定义 $\gamma^{(a)}(s')=\gamma(s'/a)$，则 $s'=as$、$ds'=a\,ds$，速度向量乘 $a^{-1}$，其平方范数乘 $a^{-1}$；标量曲率也乘 $a^{-1}$。所以
$$
 \begin{aligned}
 \mathcal L^{(a)}(\gamma^{(a)})
 &=\int_0^{a\tau}\sqrt{s'}(R^{(a)}+|\dot\gamma^{(a)}|^2)ds'\\
 &=\sqrt a\,\mathcal L(\gamma).
 \end{aligned}
$$
路径变换是双射，对路径取下确界得 $L^{(a)}(q,a\tau)=\sqrt a L(q,\tau)$。因此约化距离保持相同数值：
$$
 \ell^{(a)}(q,a\tau)=\ell(q,\tau).
$$
核的前因子 $(4\pi a\tau)^{-n/2}$ 乘 $a^{-n/2}$，而体积元乘 $a^{n/2}$，二者相消：
$$
 \boxed{\widetilde V_p^{(a)}(a\tau)=\widetilde V_p(\tau).}
 \tag{97.4}
$$
这与第八十三章平均曲率流的 Gaussian 加权面积有相同量纲逻辑；但这里的指数由时变内在度量和标量曲率的路径极小化得到，绝非普通环境距离直接放缩。

## 97.4 平坦矩形环面的精确约化体积

设 $M=\prod_{i=1}^n(\mathbb R/L_i\mathbb Z)$ 是标准平坦矩形环面，$L_i>0$，取基点为原点，静止 Ricci 流不改变度量。由练习 94.2，
$$
 \ell(q,\tau)=\frac{d(p,q)^2}{4\tau}.
$$
在以原点为中心的矩形基本域 $[-L_1/2,L_1/2]\times\cdots\times[-L_n/2,L_n/2]$ 中，距离平方正是 $\sum_i x_i^2$。边界处虽有最短路径竞争，但它们是零体积集，所以直接积分得到
$$
 \begin{aligned}
 \widetilde V_p(\tau)
  &=\prod_{i=1}^n (4\pi\tau)^{-1/2}
                       \int_{-L_i/2}^{L_i/2} e^{-x^2/(4\tau)}dx\\
  &=\prod_{i=1}^n\frac1{\sqrt\pi}
             \int_{-L_i/(4\sqrt\tau)}^{L_i/(4\sqrt\tau)} e^{-z^2}dz .
 \end{aligned}
 \tag{97.5}
$$
定义 $\operatorname{erf}(x)=2\pi^{-1/2}\int_0^x e^{-z^2}dz$，可更紧凑地写为 $\widetilde V_p(\tau)=\prod_i\operatorname{erf}(L_i/(4\sqrt\tau))$。每个因子对正 $\tau$ 严格递减并严格介于零和一之间，因而积也严格递减；在 $\tau\downarrow0$ 时趋于一，在 $\tau\to\infty$ 时趋于零。

这表明即使度量的完整曲率恒为零，闭环面的约化体积也未必恒为一。平坦 Euclidean 全空间的值恒为一，是包含了全部无限 Gaussian 尾部且没有距离割集的结果；有限周期的空间识别改变了约化距离的全局结构。

## 97.5 正 Einstein 缩放模型的大时间极限

还可取紧闭 Einstein 初始度量 $g_0$，$\operatorname{Ric}_{g_0}=\lambda g_0$，其中 $\lambda>0$。反向缩放 $g(\tau)=(1+2\lambda\tau)g_0$ 在任意大反向时间光滑。令 $b=\sqrt\tau$、
$I(b)=\int_0^b(1+2\lambda r^2)^{-1}dr$。练习 94.3 已证明
$$
 \ell(q,\tau)=\frac{d_0(p,q)^2}{4bI(b)}
                        +\frac n2\left(1-\frac{I(b)}b\right).
$$
由于 $\lambda>0$，
$$
 I(b)=\frac1{\sqrt{2\lambda}}\arctan(\sqrt{2\lambda}\,b)
                 \longrightarrow\frac{\pi}{2\sqrt{2\lambda}}>0 .
$$
初始直径有限，故 $\ell(q,\tau)\to n/2$ 一致。而体积元为 $(1+2\lambda\tau)^{n/2}dV_{g_0}$。于是
$$
 \begin{aligned}
 \lim_{\tau\to\infty}\widetilde V_p(\tau)
  &=\lim_{\tau\to\infty}
   \left(\frac{1+2\lambda\tau}{4\pi\tau}\right)^{n/2}
                     \int_M e^{-\ell(q,\tau)}dV_{g_0}\\
  &=\left(\frac{\lambda}{2\pi e}\right)^{n/2}\operatorname{Vol}_{g_0}(M).
 \end{aligned}
 \tag{97.6}
$$
相比于平坦环面的零极限，这类反向收缩孤子尺度允许出现严格正的极限。式 (97.6) 的模型计算不要求在所有时间选择唯一最小路径，也和缩放不变性一致。对一般的流，我们只由单调性与非负性保证单侧极限（若流存在至所讨论的反向时间端点），不能未经额外紧性与刚性估计确定其值，也不能仅从 (97.3) 推出等号的完整几何分类。

## 习题

<div data-mb-exercise="ch97-ex01">

**练习 97.1。** 在短时归一证明中，固定 $\delta>0$，证明满足 $d_0(p,q)\ge\delta$ 的全区域对 $\widetilde V_p(\tau)$ 的贡献至多为 $C\tau^{-n/2}e^{-\delta^2/(8\tau)}$，其中 $C$ 与小时间 $\tau$ 无关。进一步说明它比任意时间幂 $\tau^m$（$m>0$）衰减得快。

</div>

<div data-mb-exercise="ch97-ex02">

**练习 97.2。** 在缩放变换 $g^{(a)}(a\tau)=a g(\tau)$ 下，直接验证光滑域的一阶关系 (94.8) 及二阶关系 (95.7) 具有相同的单位缩放。指出体积的不变量为何来自两个不同倍率的抵消。

</div>

<div data-mb-exercise="ch97-ex03">

**练习 97.3。** 对平坦 $n$ 维矩形环面，直接由 Gaussian 积分给出 (97.5)。求 $\tau\to\infty$ 时的首项渐近式，并解释为何维数 $n$ 以及各周长都影响该首项。

</div>

<div data-mb-exercise="ch97-ex04">

**练习 97.4。** 对任意闭 Ricci 平坦流形的静止流，证明
$$
 \widetilde V_p(\tau)
 =\frac{\operatorname{Vol}_g(M)}{(4\pi\tau)^{n/2}}
         \left(1-\frac{1}{4\tau\operatorname{Vol}_g(M)}
                              \int_M d_g(p,q)^2dV_g+O(\tau^{-2})\right)
$$
当 $\tau\to\infty$。这里无需距离函数在割集可微。

</div>

<div data-mb-exercise="ch97-ex05">

**练习 97.5。** 对半径为 $r$ 的标准 $n$ 维圆球（$n\ge2$），使用 (97.6) 写出大反向时间的约化体积极限，并证明半径 $r$ 在结果中完全消去。与第八十三章圆球平均曲率流模型的 Gaussian 常数比较，指出二者的维数系数并不相同。

</div>

[查看本章题解](SOLUTIONS.md#第九十七章)
