# 第四十四章　偶阶中心基数 B 样条的采样符号与基本插值函数

第四十二、四十三章讨论了基数 B 样条平移系统在 $L^2(\mathbb R)$ 中的 Gram 矩阵、Riesz 界与指数局部化的对偶基。这里转而研究一个不同的算子：不再测量两个样条函数的内积，而是要求样条在每个整数节点完全等于指定样值。对无限节点序列，这就形成了另一个双边卷积方程，其可逆性须由采样符号（不是 Gram 符号）单独证明。本章处理中心化的偶阶 B 样条，建立严格正的采样符号、指数衰减的反卷积系数及相应的基本插值函数，最后求出三次样条的闭式反卷积系数。

## 44.1　中心偶阶 B 样条与双边采样卷积

对整数 $m\ge2$ 定义中心 B 样条

$$
 \beta_m(x)=\underbrace{\mathbf1_{[-1/2,1/2]}*
                  \cdots*\mathbf1_{[-1/2,1/2]}}_{m\text{ 次}}(x),
$$

其中 $*$ 为实线卷积。边界端点处最初盒函数取值的约定不影响卷积结果。它连续、偶、非负，支撑在 $[-m/2,m/2]$，积分为一；这是通常支撑在 $[0,m]$ 的基数 $m$ 阶 B 样条平移到原点的形式，分片多项式次数为 $m-1$。采用 Fourier 变换约定

$$
 \widehat g(\xi)=\int_\mathbb R g(x)e^{-i\xi x}\,dx,
$$

则卷积公式给

$$
 \widehat{\beta_m}(\xi)
     =\left(\frac{\sin(\xi/2)}{\xi/2}\right)^m ,
 \tag{44.1}
$$

在零处以连续值一理解。

固定偶数 $m\ge2$。对系数序列 $c=(c_k)_{k\in\mathbb Z}$，形式样条为 $S_c(x)=\sum_kc_k\beta_m(x-k)$；由于基函数紧支撑，对每个 $x$ 仅有有限个非零项。记整数采样序列

$$
 a_j=\beta_m(j),\qquad j\in\mathbb Z .
$$

则样条的节点值为

$$
 S_c(n)=\sum_{k\in\mathbb Z}a_{n-k}c_k=(a*c)_n .
 \tag{44.2}
$$

其中序列卷积 $*$ 只含有限的采样核项。给定节点样值 $y=(y_n)$，插值问题正是 $a*c=y$。因为 $a_j$ 不一定等于 Kronecker 符号 $\delta_{j0}$，所以不能把样条系数直接认作样值。

## 44.2　采样符号的 Poisson 表示与统一正下界

定义有限 Fourier 多项式

$$
 A_m(\theta)=\sum_{j\in\mathbb Z}a_je^{-ij\theta}
            =\sum_j\beta_m(j)e^{-ij\theta}.
 \tag{44.3}
$$

由于 $\beta_m$ 为偶函数，$A_m$ 是实偶的 $2\pi$ 周期函数。

**定理 44.1（偶阶采样符号的严格正性）。** 对偶数 $m\ge2$，

$$
 A_m(\theta)
   =\sum_{\ell\in\mathbb Z}
              \widehat{\beta_m}(\theta+2\pi\ell)
   \ge (2/\pi)^m>0
           \quad(-\pi\le\theta\le\pi).
 \tag{44.4}
$$

**证明。** 由 (44.1)，$\widehat{\beta_m}$ 在无穷远的衰减为 $O(|\xi|^{-m})$，而 $m\ge2$。故右侧周期和对 $\theta\in[-\pi,\pi]$ 绝对一致收敛；它是连续周期函数。其第 $j$ 个 Fourier 反向系数为

$$
 \begin{aligned}
 &\frac1{2\pi}\int_{-\pi}^{\pi}
          \sum_\ell\widehat{\beta_m}(\theta+2\pi\ell)e^{ij\theta}\,d\theta\\
 &=\frac1{2\pi}\int_{\mathbb R}
                         \widehat{\beta_m}(\xi)e^{ij\xi}\,d\xi
   =\beta_m(j).
 \end{aligned}
$$

交换积分和求和由绝对一致收敛保证，换元后 $e^{-2\pi ij\ell}=1$，最后一步是连续且 Fourier 变换可积时的 Fourier 反演。因此该周期和与 (44.3) 的所有 Fourier 系数相同；由 Fourier 基完备性两者几乎处处相等，又均连续，故处处相等。

当 $m$ 为偶数，每项 $\widehat{\beta_m}(\theta+2\pi\ell)$ 非负，保留 $\ell=0$ 一项给下界。对 $|\theta|\le\pi$，在 $[0,\pi/2]$ 上正弦凹性给 $\sin u/u\ge2/\pi$（零点取值一），于是 (44.4) 成立。证毕。

这里的偶阶条件用于保证周期间每一项非负；本证明并未宣称奇阶采样符号一定不正，只是不把同一简单下界未经论证延伸到该情形。另一方面，由 $a$ 有限支撑，$|A_m|\le\sum_j|a_j|$，所以其上下界均有限。

若 $y\in \ell^2(\mathbb Z)$，序列 Fourier 变换与 Plancherel 给卷积 (44.2) 对应乘以 $A_m$。严格正下界保证乘子可逆，因此存在唯一 $\ell^2$ 系数 $c$，且

$$
 \|c\|_{\ell^2}\le (\pi/2)^m\|y\|_{\ell^2}.
 \tag{44.5}
$$

但我们还需要更强的空间局部性以及对有界样值的插值能力，因而进一步分析倒数乘子的 Fourier 系数。

## 44.3　有限符号的 Laurent 倒数具有指数衰减系数

将有限采样符号视为 Laurent 多项式

$$
 A(z)=\sum_j a_j z^j,\qquad z\ne0 .
$$

在 $z=e^{-i\theta}$ 上，$A(z)=A_m(\theta)>0$，所以在整个单位圆上无零点。Laurent 多项式乘一个适当的单项式后为普通非零多项式，故非零零点至多有限个。可选择 $0<r<1<R$，使包含单位圆的闭环带 $\{r\le|z|\le R\}$ 内没有零点。因此 $B(z)=1/A(z)$ 在包含该闭环带的某开环带上全纯，具有唯一 Laurent 展开

$$
 B(z)=\sum_{k\in\mathbb Z}b_k z^k .
 \tag{44.6}
$$

对 $k\ge0$，取半径 $R$ 的 Cauchy 系数公式，得 $|b_k|\le M_R R^{-k}$，其中 $M_R=\max_{|z|=R}|B(z)|$。对 $k=-l<0$，取半径 $r$，得 $|b_{-l}|\le M_r r^l$。所以存在 $C>0,0<\rho<1$，使

$$
 |b_k|\le C\rho^{|k|}\qquad(k\in\mathbb Z).
 \tag{44.7}
$$

特别 $b\in\ell^1$，且每个固定非负幂的加权绝对和 $\sum_k(1+|k|)^d|b_k|$ 均有限。将 (44.6) 限制于单位圆，级数绝对收敛，且 $A(z)B(z)=1$，比较 Laurent 系数即得

$$
 a*b=b*a=\delta,\qquad
 \delta_k=\begin{cases}1,&k=0,\\0,&k\ne0.\end{cases}
 \tag{44.8}
$$

因此对于任意有界或平方可积样值 $y$，系数可写成 $c=b*y$。有界情形中求和绝对收敛，且 $a$ 有限支撑、$b$ 绝对可和，交换卷积顺序合法，所以 (44.8) 给 $a*c=y$ 并证明这种有界系数解唯一（若 $a*c=y$，再卷积 $b$ 即可）。平方可积情形由 $\ell^1*\ell^2\subseteq\ell^2$ 也成立，并与 (44.5) 的解一致。

## 44.4　基本插值函数与有界数据的稳定插值

定义基本插值函数

$$
 L_m(x)=\sum_{k\in\mathbb Z}b_k\beta_m(x-k).
 \tag{44.9}
$$

由紧支撑，每点是有限和。对整数 $n$，(44.8) 给

$$
 L_m(n)=(a*b)_n=\delta_{n0}.
 \tag{44.10}
$$

这正是中心样条平移系统的插值基本函数性质。由 (44.7)，仅当 $|x-k|\le m/2$ 时该项非零；这样的整数 $k$ 数量至多 $m+1$，且 $|k|\ge |x|-m/2$。因 $\beta_m$ 连续且有界，存在仅依赖 $m$ 与反卷积界的常数 $C_1>0$ 使

$$
 |L_m(x)|\le C_1\rho^{|x|} \quad(x\in\mathbb R).
 \tag{44.11}
$$

因此对任意有界节点数据 $y$，定义

$$
 (\mathcal I_m y)(x)=\sum_{n\in\mathbb Z} y_n L_m(x-n).
 \tag{44.12}
$$

该级数逐点绝对收敛且在每个紧区间一致收敛（指数尾统一可求和），因而给连续函数。插值性质来自 (44.10)：$(\mathcal I_m y)(k)=y_k$ 对所有整数 $k$。又有

$$
 \|\mathcal I_m y\|_\infty\le
   \Lambda_m\|y\|_{\ell^\infty},\qquad
 \Lambda_m=\sup_{x\in\mathbb R}\sum_{n\in\mathbb Z}|L_m(x-n)|<\infty .
 \tag{44.13}
$$

其有限性由 (44.11) 以及绝对值平移和以一为周期（只需在 $[0,1]$ 上取上确界）得到。这个 $\Lambda_m$ 是无限等距插值的一致稳定常数，不同于有限节点处的有限矩阵条件数。通过交换 (44.9)、(44.12) 的绝对收敛和（对固定 $x$ 最终仅有限个相关基函数），还可将输出写为原样条展开 $S_{b*y}(x)$。因此它确实是我们从采样卷积反解的样条，而不是另外某个匹配整数值的连续函数。

## 44.5　三次中心 B 样条的反卷积闭式

当 $m=4$ 时，由中心三次 B 样条的分片公式或四重盒卷积可直接算出

$$
 a_0=\frac23,\qquad a_{-1}=a_1=\frac16,\qquad
 a_j=0\ (|j|\ge2).
$$

因此

$$
 A_4(\theta)=\frac23+\frac13\cos\theta,
                \qquad \min A_4=\frac13.
$$

为了求反卷积 $b$，由 $a*b=\delta$ 得双边递推

$$
 b_{j-1}+4b_j+b_{j+1}=6\delta_{j0}.
 \tag{44.14}
$$

对 $j\ne0$，特征根为 $-2\pm\sqrt3$，其中 $r_0=-2+\sqrt3$ 满足 $|r_0|<1$。考虑指数衰减偶序列 $b_j=Cr_0^{|j|}$。它在所有 $j\ne0$ 满足齐次递推；在 $j=0$，$(4+2r_0)C=6$，故 $C=\sqrt3$，得到

$$
 b_j=\sqrt3(-2+\sqrt3)^{|j|}.
 \tag{44.15}
$$

它满足 (44.14) 且绝对可和；由反卷积唯一性，这正是 (44.6) 的系数。特别 $b_j$ 随距离指数变小并交替变号，不能因为原 B 样条非负就假定插值反卷积系数非负。相应基本插值函数 (44.9) 也是局部样条的指数加权组合，下一章将证明它恰好再现全部次数小于四的多项式，并给一般偶阶相应结论。

**小结。** 整数样条插值对应采样序列的卷积，而不是平移基的 Gram 卷积。偶阶中心样条的周期化 Fourier 变换提供统一采样符号正下界，倒数的 Laurent 展开则给指数衰减的反卷积系数。由这些系数构造的基本插值函数严格匹配整数节点、具有全局指数局部性，并给有界数据的稳定插值。

## 习题

<div data-mb-exercise="ch44-ex01">

当 $m=2$ 时，证明 $\beta_2(x)=(1-|x|)_+$，求采样符号、反卷积及基本插值函数。

</div>

<div data-mb-exercise="ch44-ex02">

对于 $m=4$ 的采样符号 $A_4(\theta)=(2+\cos\theta)/3$，给出精确上下界，并说明 $\ell^2$ 反卷积算子范数的最佳值。

</div>

<div data-mb-exercise="ch44-ex03">

验证 (44.15) 在 $j=0,1,-1$ 的卷积方程 (44.14)。计算全部反卷积系数之和。

</div>

<div data-mb-exercise="ch44-ex04">

取样值 $y_n=\delta_{n0}$，求 (44.12) 的插值结果，说明其系数序列和样值序列是否相同。

</div>

<div data-mb-exercise="ch44-ex05">

若样值同时受到一致误差 $|\widetilde y_n-y_n|\le\varepsilon$，使用 (44.13) 给两插值函数的误差上界，并说明为什么指数局部性使远处单节点误差的影响衰减。

</div>
