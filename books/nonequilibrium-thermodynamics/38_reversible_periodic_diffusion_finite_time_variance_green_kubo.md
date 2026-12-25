# 第三十八章　处于平衡的周期扩散，其有限观测时间的位移方差为什么逐渐降低

此前几章从周期修正坐标计算长时间有效扩散，并证明了完整的扩散极限。在平衡（零定常流）时，还能更直接回答：经过有限观测时间 $t$ 时，所测的位移方差怎样从局部自由扩散过渡到更小的长时间扩散？本章利用可逆生成元的对称性及漂移的平衡自相关推导一个精确的有限时间恒等式，证明这个方差斜率估计单调趋向有效值，并求出领先的 $1/t$ 修正。所用符号、关联函数与路径过程均在本模型中定义。

## 38.1　平衡生成元与关联函数

沿用第三十五章周期扩散，但本章假设 $b$ 光滑周期且 $\mathcal A=0$，即 $b=D\Phi'$、$\Phi$ 周期。初始相位按 $p_{\rm s}=e^\Phi/Z_+$ 分布，并独立于未来噪声。记平衡密度为 $p=p_{\rm s}$，有 $Dp'=bp$，平均速度 $v=0$、$\int b p=0$（由积分 $p'$ 的周期性得到）。相位半群 $P_t$ 的生成元可以写为
$$
 \mathcal L f=D p^{-1}(pf')',\qquad
 \langle f,\mathcal L g\rangle_p=-D\int_0^L f'g'p\,dx,
 \tag{38.1}
$$
其中实内积 $\langle f,g\rangle_p=\int fg p$。这个公式由周期分部积分获得。因生成元的对称性，半群也自伴：对光滑 $f,g$，考虑 $\langle P_s f,P_{t-s}g\rangle_p$ 在 $0<s<t$ 的导数，使用 (38.1) 两项相消，所以两端相等，再由有界性和密度推广到 $L^2(p)$。这里仍利用光滑周期系数的通常抛物型反向方程。

定义漂移的平衡自相关函数
$$
 C(t)=\mathbb E[b(X_0)b(X_t)]=\langle b,P_tb\rangle_p
         =\|P_{t/2}b\|_{L^2(p)}^2\ge0.
 \tag{38.2}
$$
最后一步使用半群性质及自伴性。只要 $b\not\equiv0$，就有 $C(t)>0$ 对每个有限 $t\ge0$：若 $P_{t/2}b=0$ 对某 $t>0$，通过自伴性得 $\|P_{t/4}b\|^2=\langle b,P_{t/2}b\rangle=0$；递次减半时间并用零时刻的强连续性得 $b=0$，矛盾。

**引理 38.1（平衡关联的指数可积性）。** 设 $\rho=D(p_{\min}/p_{\max})(2\pi/L)^2>0$，其中 $p$ 的极值取在周期闭区间上。对零 $p$-平均函数 $f$，
$$
 \|P_t f\|_{L^2(p)}\le e^{-\rho t}\|f\|_{L^2(p)},\qquad
 0\le C(t)\le\|b\|_{L^2(p)}^2 e^{-\rho t}.
 \tag{38.3}
$$

**证明。** 记 $\bar f$ 为普通 Lebesgue 周期平均。因 $p$ 是概率密度，
$$
 \operatorname{Var}_p(f)=\inf_{a\in\mathbb R}\int(f-a)^2p\,dx
   \le p_{\max}\int(f-\bar f)^2dx
   \le\frac{p_{\max}}{p_{\min}}\left(\frac L{2\pi}\right)^2
                          \int f'^2p\,dx .
$$
中间使用圆周 Fourier Poincaré 不等式（去掉常数模）。对光滑中心化函数的半群像，$p$-均值保持零；由 (38.1)，
$\frac d{dt}\|P_t f\|_p^2=-2D\int|(P_tf)'|^2p\,dx\le-2\rho\|P_t f\|_p^2$，积分得范数衰减。由平滑和 $L^2(p)$ 稠密性将其延拓到一般零均值函数。对 $b$ 使用 (38.2) 的半时刻范数公式，得关联界。证毕。

## 38.2　精确有限时间位移方差及噪声交叉项

令 $Y_t=X_t-X_0$（实轴累计位移，不是圆周差）。由 (35.1)，$Y_t=\int_0^t b(X_s)ds+\sqrt{2D}W_t$，且 $\mathbb E Y_t=0$。平稳性和 (38.2) 立即给漂移时间积分的平方期望
$$
 \mathbb E\left(\int_0^t b(X_s)ds\right)^2
      =2\int_0^t(t-r)C(r)dr.
 \tag{38.4}
$$
但 Brownian 噪声与后续漂移并不独立，因此不能忽略交叉项。我们需要计算它的确切值。

**引理 38.2（平衡中的噪声—漂移交叉）。** 对 $0\le s\le t$，
$$
 \mathbb E[W_t b(X_s)]
   =-\sqrt{2/D}\int_0^s C(r)dr .
 \tag{38.5}
$$

**证明。** 对固定 $s$，将反向方程的解 $P_{s-r}b$ 在 $X_r$ 上应用 Itô 公式，因时间导数和生成元相抵，
$$
 b(X_s)=P_s b(X_0)
       +\sqrt{2D}\int_0^s(P_{s-r}b)'(X_r)dW_r.
$$
光滑周期函数和光滑系数确保在有限时间区间可用这一反向方程，导数有界，故随机积分平方可积。与 $W_t$ 取乘积期望：第一项只依赖初始相位，未来噪声独立故贡献为零；二重 Itô 等距和定常性给
$$
 \mathbb E[W_t b(X_s)]
    =\sqrt{2D}\int_0^s\int_0^L p(x)(P_{s-r}b)'(x)\,dx\,dr.
$$
周期分部积分，利用 $p'=bp/D$，内积分等于 $-D^{-1}\langle b,P_{s-r}b\rangle_p=-C(s-r)/D$。代回并换元得 (38.5)。证毕。

**定理 38.3（平衡位移方差的有限时间 Green–Kubo 型恒等式）。** 对任意 $t>0$，
$$
 \frac{\operatorname{Var}(X_t-X_0)}{2t}
    =D-\int_0^t(1-r/t)C(r)dr .
 \tag{38.6}
$$

**证明。** 展开 $Y_t^2$ 的期望。漂移项由 (38.4) 为 $2\int_0^t(t-r)C(r)dr$，噪声平方项为 $2Dt$。再用 (38.5) 计算交叉项为
$$
 2\sqrt{2D}\int_0^t\mathbb E[W_t b(X_s)]ds
   =-4\int_0^t\int_0^s C(r)dr\,ds
   =-4\int_0^t(t-r)C(r)dr .
$$
各积分交换在有限时间内由有界漂移和 Brownian 二阶矩保证。合并三项，利用 $\mathbb EY_t=0$ 并除以 $2t$，得到 (38.6)。证毕。

这个公式中特别重要的是负号：仅将漂移的时间自相关加到自由扩散上会得到相反的修正方向。平衡密度的对数梯度与漂移相联系，恰使 Brownian 噪声同后来漂移的交叉项产生两倍于自身关联积分的负贡献，从而总修正为抑制而不是增加。

## 38.3　从局部自由扩散向有效扩散的单调趋近

定义 $D_t=\operatorname{Var}(X_t-X_0)/(2t)$。由 (38.6) 和连续的非负相关函数，对 $t>0$ 求导得
$$
 \frac{dD_t}{dt}=-\frac1{t^2}\int_0^t r C(r)dr\le0 .
 \tag{38.7}
$$

**推论 38.4（平衡扩散的单调观测尺度）。**
$$
 D_t\downarrow D_{\rm eff}
       =D-\int_0^\infty C(r)dr,\qquad
 \lim_{t\downarrow0}D_t=D.
 \tag{38.8}
$$
如果 $b$ 非零，则 $D_t$ 随 $t$ 严格递减，且任意有限 $t>0$ 有 $D_{\rm eff}<D_t<D$；$b=0$ 时恒等于 $D$。

**证明。** 关联函数连续、有界，故 (38.6) 中有限时积分随 $t\downarrow0$ 趋零。由引理38.1，$C$ 在全轴非负可积；随着 $t\to\infty$，$({\bf1}_{r\le t})(1-r/t)C(r)\to C(r)$，由支配收敛得 (38.8)，而极限正是定义 (36.5) 的 $D_{\rm eff}$。单调性来自 (38.7)，非零漂移时由 $C(r)>0$ 得严格性。若 $b=0$，$C=0$，直接成立。证毕。

这条性质仅适用于零净流、可逆的模型和定常相位初值下的位移方差。上一章的任意相位长时间极限不自动给出其有限时间方差单调性；非零净流中的生成元也不再具有 (38.1) 的对称性，不能不加论证地将 (38.8) 的单调关系照搬。

## 38.4　领先的有限时间修正由平衡正确子确定

在平衡时，第三十六章的修正子可取 $\chi$ 满足 $\mathcal L\chi=-b$、$\int\chi p=0$。由 (38.1) 与半群，在该解的定义下，
$$
 P_t\chi-\chi=-\int_0^t P_r b\,dr .
$$
由 (38.3) 可取 $t\to\infty$ 在 $L^2(p)$ 得
$$
 \chi=\int_0^\infty P_r b\,dr,\qquad
 \int_0^\infty C(r)dr=\langle b,\chi\rangle_p
                         =D\int_0^L|\chi'|^2p\,dx.
 \tag{38.9}
$$
其中对内积与积分的交换由指数衰减成立，最后一步用 $\mathcal L\chi=-b$ 及 (38.1)。因此 (38.8) 给 $D_{\rm eff}=D-D\int|\chi'|^2p$。这与 (36.6) 的 $D\int(1+\chi')^2p$ 一致，因为周期分部积分 $\int\chi'p=-\int \chi p'=-D^{-1}\langle\chi,b\rangle_p=-\int|\chi'|^2p$。

**定理 38.5（领先 $1/t$ 修正）。** 在以上条件下，
$$
 D_t=D_{\rm eff}+\frac{\|\chi\|_{L^2(p)}^2}{t}
                   +O\!\left(\frac{e^{-\rho t}}{t}\right)
                  \qquad(t\to\infty).
 \tag{38.10}
$$
其中 $\rho$ 可取引理38.1 的常数。

**证明。** 用 (38.9) 的 $\chi$ 表示及自伴性，
$$
 \begin{aligned}
 \|\chi\|_p^2
   &=\int_0^\infty\int_0^\infty
                 \langle P_s b,P_r b\rangle_p\,ds\,dr\\
   &=\int_0^\infty\int_0^\infty C(s+r)\,ds\,dr
     =\int_0^\infty u C(u)\,du.
 \end{aligned}
$$
指数衰减保证所有积分绝对收敛（还可用非负性交换积分）。由 (38.6)、(38.8)，
$$
 \begin{aligned}
 D_t-D_{\rm eff}
 &=\frac1t\int_0^t r C(r)dr+\int_t^\infty C(r)dr\\
 &=\frac{\|\chi\|_p^2}{t}
      -\frac1t\int_t^\infty (r-t)C(r)dr .
 \end{aligned}
$$
最后一项利用 $C(r)\le\|b\|_p^2e^{-\rho r}$，其绝对值至多 $\|b\|_p^2 e^{-\rho t}/(\rho^2 t)$，正是所需误差阶。证毕。

归一化 $\int\chi p=0$ 对该公式至关重要；若任意更改 $\chi$ 的加法常数，则平方范数会改变，但关联积分不变。用未中心化正确子时应将 (38.10) 中的范数平方改为其平衡方差。这样，有限观测时间被系统性高估的那一项，不是一个任意选择的拟合常数，而是平衡正确子本身的平方积分。

## 习题

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 直接用平衡关系 $Dp'=bp$ 对 $\int f\,\mathcal Lg\,p$ 分部积分，求 (38.1)。再由加权 Poincaré 不等式证明引理38.1 的一个显式衰减常数。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 从反向半群的鞅表示重新计算 $\mathbb E[W_t b(X_s)]$ 对 $s\le t$ 的公式，指出哪一步使用初始相位定常、哪一步使用零流平衡。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 用 (38.6)–(38.7) 证明若漂移非零，则 $D_t$ 对所有 $t>0$ 严格递减；并求 $t\downarrow0$ 时 $D_t$ 的一次展开（余项可写为 $o(t)$）。

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 对某个抽象的关联函数 $C(r)=c e^{-\omega r}$（$c,\omega>0$），把它代入 (38.6) 求有限时间公式、长时间极限和 $1/t$ 修正。这里仅作公式核对，不要求它一定来自某个周期扩散。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 为什么 (38.10) 必须用零 $p$-均值修正子？用任意常数平移的修正子写出正确的 $1/t$ 系数，并验证若 $b=0$ 该系数为零。

</div>
