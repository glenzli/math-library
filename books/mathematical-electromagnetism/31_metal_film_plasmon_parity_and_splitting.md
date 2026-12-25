# 第三十一章　同一片金属膜的两个表面，怎样把一支光分成两支模

上一章的一道界面有一支 TM 表面模。把金属做成两侧介质相同的薄膜以后，两个界面的衰减尾巴会在膜里重叠。若只把两份单界面解简单相加，膜面两边的条件一般不会同时满足；按中面对称性分成两类，再逐个匹配，才能求出真正的模。这里把磁场奇偶和电势奇偶分别记录，因为二者的名称互换，很容易由名字推错哪支波的频率较高。

## 31.1　膜内不再只选一个指数，要先选奇偶

设金属占 $-a<z<a$（$a>0$），外面两侧为相同的实介质 $d>0$，金属实介电常数为 $\epsilon_m(\omega)<0$，无损、非磁且没有额外面源。在固定 $\beta>0$ 寻找随 $|z|$ 增大而衰减的 TM 模。用 (30.1) 的 $\kappa_m,\kappa_d$，取 $\kappa_d>0$。由于波动方程及界面条件关于 $z=0$ 反射不变，可把磁场幅度 $H_y=H(z)$ 分解为偶与奇的解。在金属膜内分别可以写成 $\cosh(\kappa_m z)$ 和 $\sinh(\kappa_m z)$ 的倍数。

上表面把 $H(a)$ 同外侧 $H(a)e^{-\kappa_d(z-a)}$ 匹配，再匹配 $\epsilon^{-1}H'$。下表面条件由奇偶性同时满足，因此得到两条精确的模式方程：
$$
\begin{aligned}
  H\text{ 偶}:&\qquad
       \frac{\kappa_m}{\epsilon_m}\tanh(\kappa_m a)+\frac{\kappa_d}{d}=0,\\
  H\text{ 奇}:&\qquad
       \frac{\kappa_m}{\epsilon_m}\coth(\kappa_m a)+\frac{\kappa_d}{d}=0 .
\end{aligned}
\tag{31.1}
$$
奇态的 $H(0)$ 为零，但 $H(a)$ 不为零，故在 $a>0$ 时除以 $H(a)$ 合法。式中「偶」与「奇」特指磁场分量的幅度，不是两外表面的电荷是否同号，也不是电势关于中面的奇偶。

## 31.2　静电近似为什么会给出两条一高一低的频率

若可忽略传播滞后，在每层解 $\Phi''=\beta^2\Phi$，电势沿 $x$ 的共同因子仍为 $e^{i\beta x}$。电势和 $\epsilon\Phi'$ 在膜面连续（外侧仍指数衰减）。在膜内取 $\Phi$ 偶的 $\cosh(\beta z)$ 或奇的 $\sinh(\beta z)$ 后，
$$
       \Phi\text{ 偶}:\ \epsilon_m=-d\coth(\beta a),\qquad
       \Phi\text{ 奇}:\ \epsilon_m=-d\tanh(\beta a).
\tag{31.2}
$$
这也可以从 (31.1) 令 $\kappa_m,\kappa_d\to\beta$ 得到：$\Phi$ 偶时法向电场为奇，且在膜内 $E_z$ 正比于 $H$，所以对应 $H$ 奇；反之对应 $H$ 偶。这个近似适用于两侧 $|\epsilon_j|\omega^2/(c^2\beta^2)$ 都小的语境，也可在固定 $\beta,a$ 下把 $c^{-2}$ 作为趋零的模型参数严谨比较。后一种说法中，两条 Drude 根在极限方程里都是简单根（$\epsilon_m'(\omega)>0$ 且 $\epsilon_m\ne0$），因此小的滞后项确有附近的继续分支。静电近似不是所有膜厚和波数下都成立的恒等式。

对 $\epsilon_m(\omega)=\epsilon_\infty-\omega_p^2/\omega^2$、$\epsilon_\infty>0$，(31.2) 给
$$
 \omega_{\Phi\,\mathrm{even}}=\frac{\omega_p}{\sqrt{\epsilon_\infty+d\coth(\beta a)}},
 \qquad
 \omega_{\Phi\,\mathrm{odd}}=\frac{\omega_p}{\sqrt{\epsilon_\infty+d\tanh(\beta a)}} .
\tag{31.3}
$$
同一 $\beta a>0$ 下，前者低于 $\omega_{\rm sp}=\omega_p/\sqrt{\epsilon_\infty+d}$，后者高于它。厚膜极限中，两频率都趋向单界面值；令 $q=e^{-2\beta a}$，展开双曲函数可得分裂
$$
     \omega_{\Phi\,\mathrm{odd}}-\omega_{\Phi\,\mathrm{even}}
                      \sim \frac{2d\,\omega_{\rm sp}}{\epsilon_\infty+d}\,q .
\tag{31.4}
$$
此处 $q$ 的指数用的是两表面间距离 $2a$，不是半膜厚。这个计算比较的是同一平行波数的两个本征频率，不是固定频率时各自的衰减长度。薄膜表面激发的早期理论见 [Ritchie 的论文](https://doi.org/10.1103/PhysRev.106.874)。

## 31.3　保留传播时，厚膜分裂由真正的金属衰减长度决定

**命题 31.1（精确 TM 方程在厚膜极限的局部分裂）。** 在固定 $\beta>0$，令 $\omega_0$ 为上一章的单界面 Drude 模频率，并定义
$$
 F_0(\omega)=\frac{\kappa_m(\omega)}{\epsilon_m(\omega)}
                  +\frac{\kappa_d(\omega)}d,\qquad
 Q_0=\frac{\kappa_m(\omega_0)}{\epsilon_m(\omega_0)}<0 .
$$
当 $a\to\infty$，(31.1) 每个奇偶方程都在 $\omega_0$ 附近恰有一根，并且
$$
 \begin{aligned}
 \omega_{H\,\mathrm{even}}&=\omega_0+
      \frac{2Q_0}{F_0'(\omega_0)}e^{-2\kappa_m(\omega_0)a}
                            +o(e^{-2\kappa_m(\omega_0)a}),\\
 \omega_{H\,\mathrm{odd}}&=\omega_0-
      \frac{2Q_0}{F_0'(\omega_0)}e^{-2\kappa_m(\omega_0)a}
                            +o(e^{-2\kappa_m(\omega_0)a}).
 \end{aligned}
\tag{31.5}
$$
这里 $F_0'(\omega_0)<0$，故对足够厚的膜，磁场偶态位于较高频率。

**证明。** 沿单界面支 $\beta=\beta_*(\omega)$，$F_0(\omega,\beta_*(\omega))=0$，且第 30 章已得 $\beta_*'(\omega)>0$。在这个零点处，
$$
 \partial_\beta F_0=\beta\left(\frac{1}{\epsilon_m\kappa_m}+\frac{1}{d\kappa_d}\right)>0
$$
（括号正是 (30.5) 的净功率括号），故固定 $\beta$ 的导数 $F_0'(\omega_0)=-\partial_\beta F_0\,\beta_*'(\omega_0)<0$。在 $\omega_0$ 的小闭邻域内，两个膜方程的左边都以一阶连续导数收敛到 $F_0$：$\kappa_m$ 有正下界，$\tanh,\coth$ 的误差指数小，取 $\omega$ 导数只多一个 $a$。因此两边的符号及导数保留，分别存在唯一本地根。令 $E=e^{-2\kappa_m(\omega_0)a}$，把各左边在 $\omega_0$ 处展开，偶态残值 $-2Q_0E+O(E^2)$，奇态为 $2Q_0E+O(E^2)$。对各根与 $\omega_0$ 用中值定理，其分母导数趋于 $F_0'(\omega_0)$，立得 (31.5)。$\square$

所以静电分裂的 $e^{-2\beta a}$ 是真正尾巴因子 $e^{-2\kappa_m a}$ 在无滞后范围内的版本。固定物理材料时，不能先放弃滞后再把近似指数当成任意大厚度下的严格误差控制。关于包含传播滞后的金属膜色散，可对照 [Economou 的原始计算](https://doi.org/10.1103/PhysRev.182.539)。

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1　为什么两种奇偶标签会换位。** 从两层的电势拼接独立得到 (31.2)，并用 $E_z=-\partial_z\Phi$ 与 (30.1) 核对相应的 $H$ 奇偶。

</div>

<div data-mb-exercise="ch31-ex02">

**31.2　一个不必数值求根的薄膜。** 取 $\epsilon_\infty=d=1$、$\beta a=(\log3)/2$。在静电模型中给两支频率除以 $\omega_p$ 的精确值，并指出哪支对应磁场偶态。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3　把静电分裂系数算全。** 对 (31.3) 在 $q=e^{-2\beta a}\downarrow0$ 时分别展开两个频率到 $q$ 项，用它解释为何分裂的领先项与 (31.4) 一致。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4　膜增厚后应该用哪一个波数。** 从 (31.5) 给固定 $\beta$ 时两根之差的领先项。若半厚度从 $a$ 变为 $a+\Delta a$（$\Delta a>0$ 固定），在 $a\to\infty$ 时这两次分裂的比值趋于多少？

</div>

<div data-mb-exercise="ch31-ex05">

**31.5　小平行波数时别轻率丢掉传播。** 用 (31.3) 求固定 $a>0$、$\beta a\downarrow0$ 时两频率的首项。将该近似下较低频率同介质光线 $\sqrt d\,\omega/c$ 作数量级比较，说明为何不能用这两个首项直接代替严格 TM 色散在小 $\beta$ 时的行为。

</div>

[查看习题解答](SOLUTIONS.md#第三十一章)
