# 第三十二章　固定频率的增益趋稳，能推出整条周期样条也趋稳吗

前一章追着一条固定物理频率看，得到网格变密时它会保留多少。但一条曲线通常含有许多频率，细网格还会增加原本没有的高频格点。每条固定频率都有极限，并不自动给出整条曲线的极限。本章先用差分惩罚控制整段高频尾巴，再证明实际由样条基函数拼出的曲线一致趋向连续的周期平滑解，而不只是采样节点上的读数趋稳。

## 32.1　每条离散波在曲线上长什么样

固定周期 $L>0$，步长 $h=L/M$。沿用第31章的次数 $p\ge1$、差分阶 $q\ge1$，取物理惩罚 $\rho>0$，因此 (31.3) 中 $\tau=\rho h^{-2q}$。本章把数据取为连续周期函数 $f$ 的点样本 $y_j=f(jh)$。用归一化方式
$$
     \widehat y_{h,k}=\frac1M\sum_{j=0}^{M-1}y_j e^{-2\pi i kj/M},
            \qquad k\in I_M=\{-\lfloor M/2\rfloor,\ldots,\lceil M/2\rceil-1\},
$$
并以同样方式记 $\widehat c_{h,k}$，于是 $c_j=\sum_{k\in I_M}\widehat c_{h,k}e^{2\pi i kj/M}$。和上一章的正交变换仅差同一个尺度，增益公式不变。令 $\omega_k=2\pi k/L$，定义系数波重建的曲线
$$
         \psi_{h,k}(x)=\sum_{j\in\mathbb Z}e^{i\omega_k jh}B_p(x/h-j),
       \qquad s_h(x)=\sum_{k\in I_M}\widehat c_{h,k}\psi_{h,k}(x).
\tag{32.1}
$$
对任意 $k$，$\|\psi_{h,k}\|_\infty\le1$，因为 $B_p$ 非负且各平移的和为一。若某项非零，则 $|x-jh|\le(p+1)h$，所以
$$
    |\psi_{h,k}(x)-e^{i\omega_k x}|\le(p+1)h|\omega_k|.
\tag{32.2}
$$

## 32.2　先截去尾巴，再取有限组频率的极限

**定理 32.1（周期 P 样条的曲线一致极限）。** 对连续周期 $f$ 和固定 $\rho>0$，有
$$
  s_h\longrightarrow s_\rho
       =\sum_{k\in\mathbb Z}\frac{\widehat f_k}{1+\rho|\omega_k|^{2q}}
                    e^{i\omega_k x}\quad\text{一致收敛},
  \qquad
  \widehat f_k=\frac1L\int_0^L f(x)e^{-i\omega_k x}\,dx .
\tag{32.3}
$$
该极限也唯一最小化周期 Sobolev 空间 $H^q$ 上的泛函
$$
             J(s)=\int_0^L|s-f|^2\,dx+\rho\int_0^L|s^{(q)}|^2\,dx ,
\tag{32.4}
$$
其中导数按周期弱导数理解。

**证明。** 在 $I_M$ 内，$|\omega_k h|\le\pi$，用 $\sin u\ge 2u/\pi$ 对 $u\in[0,\pi/2]$ 得
$$
 h^{-1}\,|1-e^{-i\omega_k h}|
       =\frac{2|\sin(\omega_k h/2)|}{h}\ge\frac{4|k|}{L}.
$$
符号 $a_p$ 是非负采样权的加权和，权总和一，故 $|a_p|\le1$。公式 (31.7) 因此给每个 $k\in I_M\setminus\{0\}$ 的统一界
$$
   |\widehat c_{h,k}|\le
          \frac{\|f\|_\infty}{\rho(4|k|/L)^{2q}} .
\tag{32.5}
$$
在 (32.1) 中结合 $\|\psi_{h,k}\|_\infty\le1$，可得 $|k|>K$ 的整段离散曲线尾和一致趋小，因为 $2q>1$。目标连续级数也有独立于 $x$ 的同阶可和尾界。固定 $k$ 时，$\widehat y_{h,k}$ 由 Riemann 和趋于 $\widehat f_k$；由 (31.5)–(31.7)，系数增益趋于 $(1+\rho|\omega_k|^{2q})^{-1}$，因为 $a_p(\omega_k h)\to1$。再用 (32.2) 通过有限频段的一致极限，然后令 $K$ 增大，得 (32.3)。

对连续问题，Parseval 等式把 $J/L$ 写成
$$
  \sum_k\bigl[|\widehat s_k-\widehat f_k|^2+
                    \rho|\omega_k|^{2q}|\widehat s_k|^2\bigr].
$$
每项唯一最优的系数正是 (32.3) 中的系数。这些系数属于 $H^q$，因为 $(1+|\omega_k|^{2q})/(1+\rho|\omega_k|^{2q})^2$ 有统一上界且 $\sum_k|\widehat f_k|^2<\infty$，所以逐项极小值由同一个合法函数实现。相应的实值条件也由共轭对称满足。$\square$

(32.5) 用了 $\rho$ 固定且为正；若平滑长度随 $h$ 一起缩小，就不能把这条尾界当成独立于网格的常数。也不能仅给一个 $L^2$ 等价类就要求点样本的 Riemann 和收敛：不先选连续代表、或不改用格上平均，同一个等价类能给完全不同的点样本。

## 习题

<div data-mb-exercise="ch32-ex01">

**32.1　常值和单个余弦各剩多少。** 若 $f$ 为常数，求任意网格上的 $s_h$。若 $f(x)=\cos(2\pi kx/L)$，其中 $k\ne0$ 为固定整数，给出一致极限。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2　系数上的波不等于节点上的波。** 对一次 $B$ 样条，直接求 $\psi_{h,k}(ih)$。对固定 $k\ne0$，这个节点值与 $e^{i\omega_k ih}$ 相差的模量随 $h$ 的首阶量是多少？说明为何它不直接给最终拟合的误差首阶项。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3　样本有小误差时的整条曲线稳健性。** 只取 $q=1$。若每点读数误差的绝对值至多 $\varepsilon$，证明由它引起的曲线误差至多 $\varepsilon(1+L^2/(4\rho))$。可用 $\sum_{k\ge1}k^{-2}\le2$。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4　为什么不能只给一个平方可积等价类。** 找出两个处处有定义、在几乎处处意义下相等的周期函数，使它们在所有均匀网格上的点样本却分别恒零、恒一。用本章第一题说明这些网格曲线的极限。

</div>

<div data-mb-exercise="ch32-ex05">

**32.5　连续最优者的差值恒等式。** 对任意周期 $v\in H^q$，证明 (32.4) 满足
$$
   J(v)-J(s_\rho)=\|v-s_\rho\|_{L^2}^2+
                        \rho\|(v-s_\rho)^{(q)}\|_{L^2}^2.
$$
这条恒等式给出了怎样的唯一性和误差证书？

</div>

[查看本章题解](SOLUTIONS.md#第三十二章)
