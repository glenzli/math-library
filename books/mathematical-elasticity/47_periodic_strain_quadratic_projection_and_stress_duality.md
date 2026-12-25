# 第四十七章　给定一个不能由周期位移完全实现的应变场，最小二次能量和对应平衡张量可以怎么算

上章将任意周期对称张量分为零模、对称梯度及 Airy 势三部分，并计算普通 $L^2$ 范数下的最小不可相容距离。真实数学弹性模型的二次能量通常按材料张量加权，不等同于这个 Frobenius 投影。如果给定一个希望实现的周期应变场，本章先对常系数各向同性的二次能量求精确最小值，再对一般一致正定张量证明应变最小化与无散度对称张量的对偶公式。这是数学上的静态变分投影，不涉及非线性材料失效或特定结构应用。

## 47.1　材料加权的周期应变最小化

继续用二维环面及归一测度。给定实周期对称场 $E^*\in L^2_{\rm sym}$，考虑所有零平均周期位移中的二次能量
$$
 \mathcal E(u)=\tfrac12\int(\varepsilon(u)-E^*):
          C(x)(\varepsilon(u)-E^*)\,dx_\mu ,
 \tag{47.1}
$$
其中 $dx_\mu=(2\pi)^{-2}dx$，$C(x)$ 是对称矩阵空间上的可测自伴线性算子。假定对几乎每个 $x$ 及任意对称 $E$，
$$
 c_-|E|^2\le E:C(x)E\le c_+|E|^2
 \tag{47.2}
$$
其中 $c_\pm$ 为与 $x$ 无关的正常数，故 $C^{-1}$ 存在且一致有界。设
$$
 \Sigma=C(x)(\varepsilon(u)-E^*)
 \tag{47.3}
$$
为对应对称平衡张量。由变分，最小位移满足
$$
 \int C(x)\varepsilon(u):\varepsilon(v)\,dx_\mu
   =\int C(x)E^*:\varepsilon(v)\,dx_\mu
 \quad(v\in\dot H^1_0).
 \tag{47.4}
$$
双线性形式连续且由 (47.2) 和第42章 Korn 不等式在零均值 $\dot H^1_0$ 上强制，所以 Lax–Milgram 给唯一弱解；严格凸性还保证它是 (47.1) 的唯一全局最小点。另一方面 (47.4) 等价于 $\operatorname{div}\Sigma=0$，因此由 (46.9) $\Sigma=\Sigma_0+\mathcal A\Phi$，具有唯一零平均 Airy 势。该无散度条件施加在 $\Sigma$ 上，不一定施加在 $\varepsilon(u)-E^*$ 上，特别当材料权重不是某个全空间标量时不能混淆二者。

## 47.2　常系数各向同性材料的精确势方程

假定 $C$ 为常系数二维各向同性算子，
$$
 CE=2\mu E+\lambda(\operatorname{tr}E)I_2,\qquad
 \mu>0,\quad\lambda+\mu>0 .
$$
这是二维对称矩阵空间上的严格正定条件：将 $E$ 分解为无迹部分和标量部分可得
$E:CE=2\mu|\operatorname{dev}E|^2+(\lambda+\mu)(\operatorname{tr}E)^2$。其逆为
$$
 C^{-1}\Sigma=\frac1{2\mu}
       \left(\Sigma-\frac{\lambda}{2(\lambda+\mu)}
                            (\operatorname{tr}\Sigma)I_2\right).
 \tag{47.5}
$$
记
$$
 \alpha=\frac{\lambda+2\mu}{4\mu(\lambda+\mu)}>0 .
$$

**定理47.1（常系数周期 Airy 方程）。** 若 $u$ 是 (47.1) 的最小点，则
$$
 \Sigma_0=-CE^*_0,\qquad
 \Sigma=\Sigma_0+\mathcal A\Phi,\qquad
 \alpha\,\Delta^2\Phi=-\operatorname{inc}E^*,\quad
 \Phi\in\dot H^2_0 .
 \tag{47.6}
$$
反之，此式确定唯一势和应力；场 $E^*+C^{-1}\Sigma$ 是唯一均值零周期位移的应变，该位移即最优位移。

**证明。** $\Sigma=C(\varepsilon(u)-E^*)$，由于 $C$ 常系数且 $\int\varepsilon(u)=0$，得 $\Sigma_0=-CE^*_0$。平衡给出 Airy 表示。又 $\varepsilon(u)=E^*+C^{-1}\Sigma$ 必相容；对其施加 (46.1)，由第7.4节的逆本构计算（分布偏导合法）有
$$
 \operatorname{inc}(C^{-1}\mathcal A\Phi)=\alpha\Delta^2\Phi,
$$
常张量的相容算子为零，得 (47.6)。对 $\Phi$ 可直接按非零 Fourier 频率解出
$\Phi_k=-(\operatorname{inc}E^*)_k/(\alpha |k|^4)$，且由上章的 $\dot H^{-2}$ 界保证 $\Phi\in\dot H^2_0$，唯一性也由每个非零系数确定。反向令 $\Sigma_0,\Phi$ 按此式定义，有 $\operatorname{div}\Sigma=0$。场 $E^*+C^{-1}\Sigma$ 按 (47.6) 同时有零均值与零相容算子，因此由定理46.1 是某个唯一周期零平均位移的应变。将它代入 (47.3)，得到了正确的 $\Sigma$，再用平衡等价的变分方程 (47.4)，即可识别为最小位移。证毕。

这条双调和方程的源项直接是给定应变的相容障碍，并不是任意选择的载荷。它不需要一般域的边界 Airy 条件，因为周期 Fourier 零模已单独处理。

## 47.3　加权最小值的精确不可相容二次式

对非零频率 $k$，无散度的应力系数只能在 $t\otimes t$ 方向。应用 (47.5)，
$$
 (t\otimes t):C^{-1}(t\otimes t)
   =\frac1{2\mu}\left(1-\frac{\lambda}{2(\lambda+\mu)}\right)=\alpha
 \tag{47.7}
$$
（$|t|=1$）。由 (47.6) 与 (46.7)，$\Sigma_k=-|k|^2\Phi_k\,t\otimes t$。这使得最小能量可以直接按相容残差计算。

**定理47.2（常系数各向同性最小能量）。**
$$
 \min_{u\in\dot H^1_0}\mathcal E(u)
 =\frac12 E^*_0:CE^*_0+
   \frac1{2\alpha}\|\operatorname{inc}E^*\|_{\dot H^{-2}_0}^2 .
 \tag{47.8}
$$
即只有宏观不可由周期位移产生的零模，与所有波数上的局部不相容量贡献代价；普通兼容对称梯度部分对最小值没有影响。

**证明。** 在最优位移上 $\varepsilon(u)-E^*=C^{-1}\Sigma$，故能量为 $\frac12\int\Sigma:C^{-1}\Sigma$。由 Parseval，零模与非零模在常系数加权内积下仍正交，零模贡献 $\frac12 E^*_0:CE^*_0$。每个非零模态由 (47.7) 贡献 $\frac12\alpha |k|^4|\Phi_k|^2$；$\Phi_k$ 的式子给
$$
 \frac{\alpha}{2}\sum_{k\ne0}|k|^4|\Phi_k|^2
 =\frac1{2\alpha}\sum_{k\ne0}
    \frac{|(\operatorname{inc}E^*)_k|^2}{|k|^4}.
$$
两项相加即得。证毕。

特别当 $\lambda=0$ 时，$C=2\mu I$、$\alpha=1/(2\mu)$，故 (47.8) 为
$\mu(|E_0^*|^2+\|\operatorname{inc}E^*\|_{\dot H^{-2}}^2)$，恰是普通正交距离平方 (46.12) 乘上 $\mu$。当 $\lambda\ne0$ 时，压力/体积与剪切部分的权重不同，最优位移一般不是普通 $L^2$ 投影中的位移，虽然后两者都消除所有可自由选择的周期位移成分。

**例题47.3（一个单波数不相容场）。** 令 $E^*(x)=\cos x_1\, e_2\otimes e_2$，它是第46.1题的不相容场。其均值为零，$\operatorname{inc}E^*=-\cos x_1$，故 $\Phi=\alpha^{-1}\cos x_1$。由 Airy 算子，$\Sigma=-\alpha^{-1}\cos x_1\,e_2\otimes e_2$。在归一测度上 $\|\cos x_1\|_2^2=1/2$，故最小能量为 $1/(4\alpha)$。若材料中 $\lambda=0$，它就是普通 Frobenius 残差乘 $\mu$ 的结果；若 $\lambda\ne0$，应变可额外有由逆本构产生的纵向抵消分量。

## 47.4　变系数正定材料的精确对偶形式

现在不要求 $C$ 常系数，但保留 (47.2)。记 $\mathcal S$ 为 $L^2_{\rm sym}$ 中满足 $\operatorname{div}F=0$ 的闭子空间。上章已证明它是周期对称梯度像的 Frobenius 正交补，并可由常对称张量与 Airy 势完全参数化。

**定理47.4（应变二次投影的平衡张量对偶）。** 对一般 (47.2)，
$$
 \min_{u\in\dot H^1_0}\mathcal E(u)
 =\max_{F\in\mathcal S}\left\{
   -\int F:E^*\,dx_\mu-\frac12\int F:C^{-1}(x)F\,dx_\mu\right\}.
 \tag{47.9}
$$
最大点唯一，恰是原最优位移的平衡张量 $\Sigma$。

**证明。** 对 $Z=\varepsilon(u)-E^*$ 及任意 $F$，按点配方可写
$$
 \tfrac12 Z:CZ
      \ge F:Z-\tfrac12 F:C^{-1}F,
$$
因为两边差为 $\tfrac12(Z-C^{-1}F):C(Z-C^{-1}F)\ge0$。对 $F\in\mathcal S$ 积分后 $\int F:\varepsilon(u)=0$，故右端恰为 (47.9) 中的泛函，得到任意对偶值不超过任意原能量。另一方面存在唯一最优位移 $u_*$，其 $\Sigma=C(\varepsilon(u_*)-E^*)$ 无散度，属于 $\mathcal S$。取 $F=\Sigma$ 时配方余项为零，故对偶值恰等于最小原能量，证明强对偶与最优点存在。由于 $C^{-1}$ 一致正定，对偶泛函在 $\mathcal S$ 上严格凹，最大点唯一。证毕。

因此在 $F=F_0+\mathcal A\Psi$ 的坐标中，可以把对偶问题写成常对称矩阵 $F_0$ 与周期零平均标量势 $\Psi$ 上的严格凹二次问题。材料变系数时，常张量与非零模态在 $C^{-1}(x)$ 加权下可能耦合；尤其即使 $E_0^*=0$，也无法仅从这一条件推断 $\Sigma_0=0$。上述精确对偶公式不要求把这些不同尺度强行解耦。

**推论47.5（系数无关形式的不可相容量比较）。** 对任何 (47.2) 的正定材料，
$$
 \frac{c_-}{2}
 \left[|E_0^*|^2+\|\operatorname{inc}E^*\|_{\dot H^{-2}_0}^2\right]
 \le\min\mathcal E
 \le\frac{c_+}{2}
 \left[|E_0^*|^2+\|\operatorname{inc}E^*\|_{\dot H^{-2}_0}^2\right].
 \tag{47.10}
$$

**证明。** 对任意位移，将 (47.2) 应用于 $Z=\varepsilon(u)-E^*$ 后积分，得两个常数乘普通 Frobenius 平方距离的上下界。对所有位移取下确界并使用 (46.12)，得到 (47.10)。上界也可直接取第46章普通投影位移作试探函数。证毕。

因此不论材料怎样变化，只要上下正定常数固定，最优能量便与两个纯几何相容障碍平方和双边可比；若恰好两个障碍均零，定理46.1给出可完全实现的周期位移，能量为零。反之能量为零也迫使这两个障碍同时为零。这个问题的可实现性只取决于几何相容空间，不随正定权重而改变，而最小非零代价则由材料的权重决定。

## 习题

<div data-mb-exercise="ch47-ex01">

**练习 47.1。** 将二维对称矩阵分为无迹和纯迹部分，证明 $C=2\mu I+\lambda\operatorname{tr}(\cdot) I_2$ 在 $\mu>0,\lambda+\mu>0$ 时严格正定，推导 (47.5)。

</div>

<div data-mb-exercise="ch47-ex02">

**练习 47.2。** 对常系数各向同性材料和 $E^*(x)=\cos x_1\,e_2\otimes e_2$，利用 (47.5) 求最优应变的两个对角分量，并写出相应的周期位移。

</div>

<div data-mb-exercise="ch47-ex03">

**练习 47.3。** 若 $E^*$ 是任意常对称矩阵、材料常系数正定（可不是各向同性），证明唯一零均值最小位移为零，最小能量为 $\tfrac12 E^*:CE^*$。说明为何变系数时同一结论不能由零模正交直接推出。

</div>

<div data-mb-exercise="ch47-ex04">

**练习 47.4。** 对 (47.9) 的对偶泛函，在任意无散度对称场 $F$ 方向作一阶变分，写出其最大点的弱条件。证明这与 $\Sigma$ 由某个周期位移给定的条件相符。

</div>

<div data-mb-exercise="ch47-ex05">

**练习 47.5。** 若材料是常标量权重 $C=cI$（对对称矩阵的单位算子乘 $c>0$），对任意 $E^*$ 求唯一最优位移和精确最小值。核对此时 (47.10) 两侧都成为相同值。

</div>
