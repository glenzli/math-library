# 第二十六章　扫过一个窄能隙，原来的两态振幅会留下多少

上一章的慢变单阱，前提之一是快振荡的周期始终有限。如果把系统换成两个彼此耦合的模式，慢慢扫动它们之间的频差，在扫过两条裸能级本应相交的地方，两条真正能级仍隔着一条窄缝。这时有两个不同的问题：状态是跟着最低能级走，还是留在原来的固定基模式？慢速确实有利于前一种，但「多慢才算慢」还得和缝的宽度一起算。本章用一个可精确求解的线性扫频模型回答，先分清读的是哪条概率，再从 Weber 方程的复平面对接读出指数和完整的两态散射振幅。

## 26.1　先选定要追踪的基底和扫速约定

设 $a>0$、$g\ge0$、$\varepsilon>0$，考虑
$$
 i\varepsilon\frac{d\Psi}{dt}=
 \begin{pmatrix}at&g\\g&-at\end{pmatrix}\Psi .
 \tag{26.1}
$$
瞬时本征值是 $\pm\sqrt{a^2t^2+g^2}$，所以最小能隙为 $2g$。固定基是两个对角裸态 $e_1,e_2$；当 $t<0$ 很远，最低能态趋近于 $e_1$，而 $t>0$ 很远时趋近于 $e_2$。因此从左端最低能态准备，右端依旧保持固定基 $e_1$，反而是一次非绝热跃迁。弄反定义会把所求量从一个概率变成它的补数。

令 $\tau=\sqrt{a/\varepsilon}\,t$、$\lambda=g/\sqrt{a\varepsilon}$、$\delta=\lambda^2/2$，则
$$
 i\Psi'=\begin{pmatrix}\tau&\lambda\\ \lambda&-\tau\end{pmatrix}\Psi ,
 \tag{26.2}
$$
撇号以下表示对 $\tau$ 求导。实对称矩阵使范数守恒，迹零使任意基本解的行列式不随 $\tau$ 变。左右无穷远的幅度比较还须去掉快速相位。令
$$
 \phi(\tau)=\frac{\tau^2}{2}+\delta\log(\sqrt2|\tau|),\qquad
 P(\tau)=\operatorname{diag}(e^{-i\phi(\tau)},e^{i\phi(\tau)}) .
 \tag{26.3}
$$
$P$ 只在远端用，不拿它穿过 $\tau=0$。若 $c_\pm=\lim_{\tau\to\pm\infty}P(\tau)^*\Psi(\tau)$ 存在，则定义 $c_+=S_\lambda c_-$。下节用显式解同时证明存在性与相位约定；不先假定只剥掉 $\tau^2/2$ 就可以让整个矩阵收敛。

## 26.2　一个二阶方程保留两个方向的波

暂设 $\lambda>0$，写 $\Psi=(f,h)^T$。由第一式反解 $h=(if'-\tau f)/\lambda$，代进第二式得到
$$
 f''+(\tau^2+\lambda^2+i)f=0 .
 \tag{26.4}
$$
置 $z=\sqrt2 e^{i\pi/4}\tau,\ \nu=-i\delta$，它成为 Weber 方程
$$
 f_{zz}+(\nu+\tfrac12-z^2/4)f=0.
$$
用 $D_\nu(z)$ 表示在相应扇区内以 $z^\nu e^{-z^2/4}$ 为首项的标准抛物柱函数。这里用到的两条特殊函数关系是
$$
 \begin{aligned}
 D_\nu(z)&=z^\nu e^{-z^2/4}\big(1+O(z^{-2})\big)
                        &&(|\arg z|\le\pi/4,\ |z|\to\infty),\\
 D_\nu(z)&=e^{-i\pi\nu}D_\nu(-z)
 +\frac{\sqrt{2\pi}\,e^{-i\pi(\nu+1)/2}}{\Gamma(-\nu)}D_{-\nu-1}(iz).
 \end{aligned}
 \tag{26.5}
$$
第一式及可微的完整展开见 [DLMF 12.9.1](https://dlmf.nist.gov/12.9#E1)，第二式是 [DLMF 12.2.19](https://dlmf.nist.gov/12.2#E19) 取 $+iz$ 后按 $D_\nu(z)=U(-\nu-1/2,z)$ 换写。使用扇区有必要：在 $\tau<0$ 时，$-z$ 和 $iz$ 分别在 $\pi/4$ 与 $-\pi/4$ 的射线上，这时两支都能用第一式展开。

**定理 26.1（一次线性扫频的完整散射）。** 对 (26.2)、(26.3)，$S_\lambda$ 存在且属于 $SU(2)$。若 $\lambda>0$，可写
$$
 S_\lambda=\begin{pmatrix}\alpha&-\overline{\beta}\\
 \beta&\overline\alpha\end{pmatrix},\quad
 \alpha=e^{-\pi\delta},\qquad
 \beta=-\frac{2\sqrt\pi}{\lambda}\,
       \frac{e^{-\pi\delta/2-i\pi/4}}{\Gamma(i\delta)} .
 \tag{26.6}
$$
故固定基保持概率是 $p=|\alpha|^2=e^{-\pi\lambda^2}=\exp[-\pi g^2/(a\varepsilon)]$。$\lambda=0$ 时 $S_0=I$。

**证明。** 先构造在右端属于第一通道的解 $f=e^{-\pi\delta/4}D_{-i\delta}(z)$，并由 (26.4) 的反解给 $h$。右端第一分量是 $e^{-i\phi}(1+O(\tau^{-2}))$。由可微渐近，$if'-\tau f$ 的 $\tau f$ 首项抵消，故 $h=O(\tau^{-1})$。于是右端系数是 $e_1$。在左端用 (26.5)：带 $D_\nu(-z)$ 的部分仍是第一通道，系数 $e^{-i\pi\nu}=e^{-\pi\delta}$。带 $D_{-\nu-1}(iz)$ 的部分中，记 $r=-\tau>0$，
$$
 D_{-\nu-1}(iz)
 =\frac{e^{\pi\delta/4+i\pi/4}}{\sqrt2 r}\,
       e^{i\phi(\tau)}\big(1+O(r^{-2})\big).
$$
它在 $f$ 中为 $O(r^{-1})$，但在 $if'-\tau f$ 中，两个 $-\tau f$ 首项相加而非抵消，得到 $2r f$ 的首项。把连接系数和归一化因子乘回，再除以 $\lambda$，左端第二通道系数为 $-\beta$。因此该解的左端系数是 $(\alpha,-\beta)^T$。

若 $(f,h)^T$ 是任一解，则 $(-\bar h,\bar f)^T$ 也是解，可直接代入实无迹矩阵验证。它与前一个构造正交且同范数，右端系数为 $e_2$。所以这两列构成一个行列式为一的幺正基本解；两端去相位后均有极限，左端极限是 $S_\lambda^{-1}$，首列为 $(\overline\alpha,-\beta)^T$。$\alpha$ 为实，得到 (26.6)；其余相位被 (26.3) 固定。若 $\lambda=0$，两个固定态分开演化，去掉相位后没有变化。$\square$

这个模型的停留概率与旧能级曲线的斜率定义有关。这里对角差是 $2at$，不是 $at$；若用对角差的斜率 $v=2a$，指数应写作 $-2\pi g^2/(\varepsilon v)$。在缓慢极限 $g>0$ 固定而 $\varepsilon\downarrow0$ 时，$p$ 变得指数小；在 $g$ 同时缩成 $\sqrt{a\varepsilon}$ 量级时，跃迁可以保持为常数量级。经典线性扫过可参见 [Zener 的原论文（1932）](https://doi.org/10.1098/rspa.1932.0165)；这里的概率不自动适用于任意光滑但非线性的扫频全过程。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1　哪些态被称作「保持」。** 若初态在 $t\to-\infty$ 的瞬时最低能支，分别判断 $g=0$ 与固定 $g>0,\varepsilon\downarrow0$ 时，右端主要占据哪个固定基模式。将保持概率改写成只含最小能隙和裸能级差斜率的式子。

</div>

<div data-mb-exercise="ch26-ex02">

**26.2　Weber 方程里的 $+i$ 从哪来。** 从 (26.2) 消去 $h$ 推导 (26.4)，核对 $f$ 的 Weber 指数 $\nu$；再沿相反次序消去 $f$，说明 $h$ 的原方程为何出现 $-i$。

</div>

<div data-mb-exercise="ch26-ex03">

**26.3　只剥二次相位会少掉什么。** 由 $D_{-i\delta}(z)$ 在右端的首项，求 $(e^{i\tau^2/2}f)$ 的渐近相位。证明当 $\lambda>0$、该通道非零时它并没有一个复数极限。

</div>

<div data-mb-exercise="ch26-ex04">

**26.4　不凭概率守恒核对 Gamma 相位公式。** 用 $\Gamma(i\delta)\Gamma(-i\delta)=\pi/[\delta\sinh(\pi\delta)]$ 核对 (26.6) 的 $|\beta|^2=1-e^{-2\pi\delta}$；用 Gamma 在零处的一阶极点求弱耦合时 $\beta/\lambda$ 的极限。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5　不只是一列归一化解。** 直接验证若 $(f,h)^T$ 解 (26.2)，则 $(-\bar h,\bar f)^T$ 也是解，且与第一列正交。同范数为一时这两列的行列式是多少？为何由这对解就可把「一个右端纯通道的左端振幅」还原成完整散射矩阵？

</div>

[查看习题解答](SOLUTIONS.md#第二十六章)
