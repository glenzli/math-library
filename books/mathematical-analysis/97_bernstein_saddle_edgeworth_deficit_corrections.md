# 第九十七章 一般 Bernstein 鞍点的 Edgeworth 修正与短缺量矩

上一章证明即使 Levy 测度没有密度，内部指数的正则变化仍强制倾斜分布具有全频率控制。现在利用精确倾斜累积量的积分形式，把乘法首项推进到下一阶。必须区分两种写法：使用真实累积量可得到定量余项，而只用正则变化极限代入系数一般仅有小量余项，不能在没有二阶正则变化信息时混同两者。

## 97.1 真实标准化累积量

保留上一章所有假设与记号，并令

$$
a_t=\frac{M_3(t)}{6\sigma_t^3},\qquad b_t=\frac{M_4(t)}{24\sigma_t^4},\qquad H=H_t=t\sigma_t .
$$

由第86章的导数等价关系和 $M_2=\sigma_t^2$，

$$
a_t H\to\frac{2-\alpha}{6},\qquad b_tH^2\to\frac{(2-\alpha)(3-\alpha)}{24},\qquad
\frac{M_5(t)}{\sigma_t^5}=O(H^{-3}).
$$

对于实 $\theta$，$e^{i\theta}$ 展开至四阶的余项有绝对值界 $|\theta|^5/120$。对第96.1节的连续指数积分逐项展开，得到全实轴上的加性估计

$$
\log\chi_t(u)=-u^2/2-i a_tu^3+b_tu^4+R_t(u),\qquad
|R_t(u)|\le C H^{-3}|u|^5 .
$$

余项虽在全轴有界，但随频率五次增长，不能将它在整个轴上直接指数化并当成相对小量。

## 97.2 一致 Edgeworth 型展开

**定理（带定量余项的倾斜密度展开）。** 记概率论 Hermite 多项式 $H_j^{\rm Her}(y)=(-1)^j\varphi^{(j)}(y)/\varphi(y)$（与尺度 $H$ 区分），则对 $t$ 趋无穷有

$$
p_t(y)=\varphi(y)\left[1+a_tH_3^{\rm Her}(y)
+b_tH_4^{\rm Her}(y)+\tfrac12 a_t^2H_6^{\rm Her}(y)\right]+O(H^{-3})
$$

在全实轴一致成立。对任意固定阶 $k$ 逐项求导后，也有 $O_k(H^{-3})$ 的一致余项。

**证明。** 构造近似特征函数

$$
\chi_t^{\rm app}(u)=e^{-u^2/2}\left(1-i a_tu^3+b_tu^4-\tfrac12a_t^2 u^6\right).
$$

当 $|u|\le H^{1/10}$ 时，$|a_tu^3|=O(H^{-7/10})$、$|b_tu^4|=O(H^{-8/5})$、$|R_t(u)|=O(H^{-5/2})$，整体趋零。用复指数三阶 Taylor 余项 $|e^z-1-z-z^2/2|\le C|z|^3$ 于 $|z|\le1$，将 $z=-ia_tu^3+b_tu^4+R_t(u)$ 代入，保留线性三次、四次项和三次项的平方。被舍弃的线性余项、二次交叉项以及指数余项都可用 $C H^{-3}(1+|u|^{15})$ 控制。例如 $a_t b_t u^7=O(H^{-3}|u|^7)$，而三个三次项相乘为 $O(H^{-3}|u|^9)$。因此

$$
|\chi_t(u)-\chi_t^{\rm app}(u)|\le C H^{-3}(1+|u|^{15})e^{-u^2/2}.
$$

在 $|u|>H^{1/10}$ 上，由上一章的 Fourier 统一界，$|\chi_t(u)|$ 连同任意固定幂 $|u|^k$ 的尾积分比 $H$ 的任意负幂更小（取出阻尼指数的一半，用剩余半部分保证可积）。$\chi_t^{\rm app}$ 的 Gaussian 尾具有相同性质，故

$$
\int_\mathbb R(1+|u|^k)|\chi_t(u)-\chi_t^{\rm app}(u)|du=O_k(H^{-3}).
$$

对特征函数采用逆变换核 $e^{-iuy}$，则 $(iu)^j e^{-u^2/2}$ 的逆变换为 $H_j^{\rm Her}(y)\varphi(y)$。该规则由 Gaussian 的 $j$ 阶导数 Fourier 公式或直接对反演积分微分得到。代入上述多项式近似，并利用带权积分控制各导数，即得所述展开。

## 97.3 精确系数的鞍点与分布函数修正

令 $C_t=3b_t-15a_t^2/2$。由于 $H_3^{\rm Her}(0)=0,H_4^{\rm Her}(0)=3,H_6^{\rm Her}(0)=-15$，上一节给 $p_t(0)=\varphi(0)(1+C_t+O(H^{-3}))$。取真实鞍点 $t=t_x$，由第96章的密度公式得到

$$
f(x)=\frac{e^{-I(x)}}{\sqrt{2\pi}\sigma_t}\big(1+C_t+O(H^{-3})\big).
$$

分布函数需要在 $p_t(-v/H)$ 的位置展开。Gaussian 与各个 Hermite 多项式乘 Gaussian 的导数均全局有界。Taylor 展开给（对 $v\ge0$ 一致）

$$
\frac{p_t(-v/H)}{\varphi(0)}=1+C_t+\frac{3a_t}H v-\frac{v^2}{2H^2}
+O(H^{-3}(1+v^3)).
$$

详见各项：Gaussian 在零点一阶导数为零、二阶相对于 $\varphi(0)$ 为 $-1$，故贡献 $1-v^2/(2H^2)$；$H_3^{\rm Her}\varphi$ 在零点为零、一阶导数相对于 $\varphi(0)$ 为 $-3$，故贡献 $3a_t v/H$，二阶导数有界使余项为 $O(a_t v^2/H^2)$。$H_4^{\rm Her}\varphi,H_6^{\rm Her}\varphi$ 的零点值给 $C_t$，其一阶导数有界使增量分别为 $O(b_tv/H)$、$O(a_t^2v/H)$。这些误差与一致密度余项结合都符合上式。

用 $\int_0^\infty e^{-v}v^j dv=j!$，则

$$
\boxed{F(x)=\frac{e^{-I(x)}}{\sqrt{2\pi}H}
\left(1+C_t+\frac{3a_t}{H}-\frac1{H^2}+O(H^{-3})\right).}
$$

在精确累积量系数 $C_t,a_t$ 下，这是有定量保证的下一阶修正。若希望只写出与指数 $\alpha$ 有关的系数，利用上一节导数比极限可得

$$
H^2 C_t\to c_\alpha:=\frac{(2-\alpha)(2\alpha-1)}{24},\qquad
H^2(C_t+3a_t/H-1/H^2)\to c_\alpha-\frac{\alpha}{2}.
$$

因此两个括号也分别可写成 $1+c_\alpha H^{-2}+o(H^{-2})$ 和 $1+(c_\alpha-\alpha/2)H^{-2}+o(H^{-2})$。但一般仅有正则变化，不能把这两个 $o(H^{-2})$ 无条件加强为 $O(H^{-3})$。

## 97.4 条件短缺量的密度与矩

沿用第96章的条件密度 $g_x(v)$。分母归一化系数为 $1+C_t+3a_t/H-1/H^2+O(H^{-3})$，其偏离一的量为 $O(H^{-2})$。对分母作倒数展开，再乘分子，可知

$$
g_x(v)=e^{-v}\left[1+\frac{3a_t}{H}(v-1)-\frac{v^2-2}{2H^2}\right]
+O(e^{-v}H^{-3}(1+v^3)),\qquad v\ge0.
$$

归一化中 $C_t$ 恰好相消：这是条件分布和原稀有概率的修正系数不完全相同的原因。这个误差式是绝对密度误差，而不是对指数极小的远端求统一相对误差。对任意固定实 $k\ge0$，乘 $v^k$ 再积分，由 Gamma 递推公式 $\Gamma(k+2)=(k+1)\Gamma(k+1)$，

$$
\boxed{
\mathbb E[V_x^k\mid X\le x]=\Gamma(k+1)\left[
1+\frac{3k a_t}H-\frac{k(k+3)}{2H^2}+O_k(H^{-3})\right].}
$$

特别对 $k=1$，

$$
\mathbb E[V_x\mid X\le x]=1+3a_t/H-2/H^2+O(H^{-3}).
$$

对 $k=2$ 的原始矩再减去一阶矩平方，可得条件方差 $1+6a_t/H-6/H^2+O(H^{-3})$。

当 $\psi(t)=t^\alpha$ 时，$H^2=\alpha(1-\alpha)t^\alpha$，且 $a_tH=(2-\alpha)/6,\ b_tH^2=(2-\alpha)(3-\alpha)/24$ 恰为常数。因此本章公式恢复第94至95章稳定分布的修正，并解释它们中每个常数来自哪个累积量与哪个归一化步骤。对于非幂指数，鞍点的实际累积量通常才是可靠计算的对象。

## 习题

<div data-mb-exercise="ch97-ex01">

从倾斜特征函数的指数积分推导四阶展开与五阶积分余项；并证明 $M_5/\sigma_t^5=O(H^{-3})$。

</div>
<div data-mb-exercise="ch97-ex02">

利用第96章的全频率界，给出使带权尾积分比 $H^{-3}$ 更小的明确步骤，说明固定导数阶 $k$ 不影响此结论。

</div>
<div data-mb-exercise="ch97-ex03">

详细计算 $c_\alpha$ 与分布函数下一阶极限系数；取 $\alpha=1/2$，核对密度修正与半稳定的精确密度吻合。

</div>
<div data-mb-exercise="ch97-ex04">

由条件密度展开直接积分计算 $k=1,2,3$ 的矩，再核对条件方差公式。说明为何条件短缺量的归一化密度中没有 $C_t$。

</div>
<div data-mb-exercise="ch97-ex05">

对 $\psi(t)=t^{3/4}+t^{2/3}$，求 $a_tH-5/24$ 的显式首项与数量级，并证明 $3a_t/H$ 若将 $a_tH$ 直接替为极限，一般不能保留 $O(H^{-3})$ 的精度。

</div>

[本章习题解答](SOLUTIONS.md#第九十七章)
