# 第九十六章 Weierstrass ζ 与 σ 的正规级数、零点和准周期

前两章从晶格构造 Weierstrass 椭圆函数，证明其二阶极点及三次微分方程。本章将对数导数与积分的关系继续向下追踪：为得到一阶极点的 ζ 函数，需要比椭圆函数更多的格点减项；再积分则得到零点恰是晶格的全纯 σ 函数。后两者不再真正双周期，而具有常数或指数倍的准周期。本章将证明其正规收敛性，确定归一化及准周期因子，并以留数计算两条准周期之间不可缺少的 Legendre 关系。

## 96.1 ζ 级数及微分关系

固定 $\Lambda=\mathbb Z\omega_1+\mathbb Z\omega_2$，其中 $\operatorname{Im}(\omega_2/\omega_1)>0$，$\omega_1,\omega_2$ 表示完整周期。定义 Weierstrass ζ 函数（此处并非 Riemann ζ 函数）
$$
\zeta_\Lambda(z)=\frac1z+\sum_{\lambda\in\Lambda\setminus\{0\}}
\left(\frac1{z-\lambda}+\frac1\lambda+\frac z{\lambda^2}\right).
$$
在 $|z|\le R$, $|\lambda|>2R$ 时，括号内是
$$
-\frac{z^2}{\lambda^3(1-z/\lambda)},
$$
绝对值不超过 $2R^2/|\lambda|^3$。第94章已证明晶格上倒三次幂的可和性；因此级数在避开格点的紧集一致绝对收敛。每个格点均是一阶极点且留数一，其余处全纯。通过 $\lambda\mapsto-\lambda$ 重排，$\zeta_\Lambda(-z)=-\zeta_\Lambda(z)$。逐项微分，
$$
\boxed{\zeta_\Lambda'(z)=-\frac1{z^2}-
\sum_{\lambda\ne0}\left(\frac1{(z-\lambda)^2}-\frac1{\lambda^2}\right)=-\wp(z).}
$$
逐项微分可由全纯函数的局部一致收敛定理保证，也可直接用第94章的减项导数级数验证。由 $\wp(z)=z^{-2}+3G_4z^2+5G_6z^4+O(z^6)$ 积分并利用奇性消去常数项，得到
$$
\zeta_\Lambda(z)=z^{-1}-G_4z^3-G_6z^5+O(z^7).
$$
尤其不存在一次项，这将固定下一章中 theta 表达的指数归一化。

## 96.2 准周期与 Legendre 关系

因为 $\zeta_\Lambda'=-\wp$ 为双周期，$\zeta_\Lambda(z+\omega_i)-\zeta_\Lambda(z)$ 的导数零，因此在去除离散格点的连通域等于常数 $\eta_i$。由奇性在 $z=-\omega_i/2$ 评价，得到
$$
\boxed{\zeta_\Lambda(z+\omega_i)=\zeta_\Lambda(z)+\eta_i,\qquad
\eta_i=2\zeta_\Lambda(\omega_i/2),\quad i=1,2.}
$$
为求两个常数的关系，选适当平移的基本平行四边形，其边界不含格点、内部恰含一个格点，在上述有向基的顺序下按逆时针积分。此域的唯一极点留数一，故
$$
\oint \zeta_\Lambda(z)dz=2\pi i.
$$
对沿 $\omega_1$ 方向的下边与上边，准周期 $\eta_2$ 以及反向积分使两者之和为 $-\eta_2\omega_1$。对沿 $\omega_2$ 的右边与左边使用 $\eta_1$，得它们之和为 $\eta_1\omega_2$。因此
$$
\boxed{\eta_1\omega_2-\eta_2\omega_1=2\pi i.}
$$
这就是完整周期与完整准周期规范下的 Legendre 关系。若记 $\widetilde\omega_i=\omega_i/2$、$\widetilde\eta_i=\eta_i/2$，则相应半周期关系为 $\widetilde\eta_1\widetilde\omega_2-\widetilde\eta_2\widetilde\omega_1=\pi i/2$，两套规范不能混淆。尤其 $\eta_1,\eta_2$ 不可能同时为零，ζ 不能是一个具有这些双周期的亚纯函数。这也可从一个格胞内仅有一个非零留数的极点直接看出。

## 96.3 σ 的 Weierstrass 正规乘积

定义
$$
\boxed{\sigma_\Lambda(z)=z\prod_{\lambda\in\Lambda\setminus\{0\}}
\left(1-\frac z\lambda\right)
\exp\left(\frac z\lambda+\frac{z^2}{2\lambda^2}\right).}
$$
对 $|z|\le R$、$|\lambda|>2R$，令 $w=z/\lambda$，以解析分支 $\log(1-w)=-\sum_{j\ge1}w^j/j$ 写尾部对数：
$$
\log(1-w)+w+w^2/2=-\sum_{j\ge3}\frac{w^j}{j}.
$$
其绝对值至多 $2|w|^3$，晶格倒三次幂和收敛保证对数尾局部一致绝对收敛；因此尾乘积是全纯非零函数，有限前段仅带有格点处对应的一阶零点。整个乘积是整函数、零点恰为 $\Lambda$ 且全部简单。归一化原点处 $\sigma(0)=0,\sigma'(0)=1$，因为每个其余因子在零为一。以下省略下标 $\Lambda$。

在格点之外，对归一乘积取对数导数（尾对数逐项微分），得到
$$
\frac{\sigma'(z)}{\sigma(z)}
=\frac1z+\sum_{\lambda\ne0}\left(\frac1{z-\lambda}+\frac1\lambda+\frac z{\lambda^2}\right)
=\zeta_\Lambda(z).
$$
因此 $-(\sigma'/\sigma)'=\wp$。此外 $\sigma$ 为奇函数：在除去格点的连通域，$\sigma(-z)/\sigma(z)$ 的对数导数为 $-\zeta_\Lambda(-z)-\zeta_\Lambda(z)=0$，所以该比值为常数；由原点 $\sigma(z)/z\to1$ 得常数 $-1$，再由整函数延拓即成立。结合 ζ 展开可进一步得到
$$
\sigma(z)=z\exp\left(-G_4z^4/4-G_6z^6/6+O(z^8)\right)
=z-\frac{G_4}{4}z^5-\frac{G_6}{6}z^7+O(z^9).
$$
这里 $\sigma(z)/z$ 在零附近非零，取其对数的零处常数为零，逐项积分合法；局部展开并不是对远离晶格的全局对数支的主张。

## 96.4 σ 的指数准周期

由于零点格与周期平移一致，商 $\sigma(z+\omega_i)/\sigma(z)$ 在每个格点处的可去奇点延拓成非零值，因两边同为一阶零点。它的对数导数为 $\zeta_\Lambda(z+\omega_i)-\zeta_\Lambda(z)=\eta_i$，故商乘 $e^{-\eta_i z}$ 是非零常数。取 $z=-\omega_i/2$（非格点），由奇性商为 $-1$，得
$$
\boxed{\sigma(z+\omega_i)=-e^{\eta_i(z+\omega_i/2)}\sigma(z).}
$$
其中负号由原点归一与奇性决定，不能任意省略。两个平移顺序的一致性要求准周期指数之间差为 $\eta_1\omega_2-\eta_2\omega_1$ 的指数倍，其值恰 $e^{2\pi i}=1$，与 Legendre 关系吻合。

若对格点施加非零复伸缩 $c$，由收敛级数、乘积直接换指标可得
$$
\zeta_{c\Lambda}(cz)=c^{-1}\zeta_\Lambda(z),\qquad
\sigma_{c\Lambda}(cz)=c\,\sigma_\Lambda(z).
$$
因此 ζ 与 σ 的归一化并非额外任意的尺度选择；它们与之前的 $\wp(cz;c\Lambda)=c^{-2}\wp(z;\Lambda)$ 严格相容。

## 习题

<div data-mb-exercise="ch96-ex01">

证明 ζ 级数局部一致绝对收敛、奇性及 $\zeta_\Lambda'=-\wp$，求原点 Laurent 展开的前三个非零项。

</div>
<div data-mb-exercise="ch96-ex02">

由原点极点与周期平行四边形留数积分证明完整周期的 Legendre 关系，再换成半周期规范。

</div>
<div data-mb-exercise="ch96-ex03">

证明 σ 正规乘积收敛、简单格点零点及对数导数恒等式，说明它为何为奇函数。

</div>
<div data-mb-exercise="ch96-ex04">

由 ζ 准周期推导 σ 指数准周期，并检验交换两基周期的平移顺序不矛盾。

</div>
<div data-mb-exercise="ch96-ex05">

证明 ζ、σ 在晶格伸缩下的公式；若 $\omega_1=1,\omega_2=i$ 且 $i\Lambda=\Lambda$，求 $\eta_1,\eta_2$。

</div>

[本章习题解答](SOLUTIONS.md#第九十六章)
