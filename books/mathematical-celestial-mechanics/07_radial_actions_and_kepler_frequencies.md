# 第七章　不用追踪整条椭圆，怎样从作用量读出两个频率

前几章在真实时间或转角中直接追踪轨道。也可以换一种问法：只保留径向距离和径向速度，每过一个往返，它们会在平面上围出一块面积。这个面积随能量和角动量怎样变化？两个导数分别回答两个问题：从近心点走到下一个近心点要多久，这段时间里方向又转过多大角度。反平方引力恰好让两种频率相等，椭圆的闭合就在这组导数里。

## 7.1 把径向的一圈画在位置和速度平面内

沿用第三章的记号：$\rho>0$ 是两天体的相对距离，$h=\|\mathbf L\|/\mu>0$ 是单位约化质量的角动量，$\theta$ 沿运动方向递增。先考虑一般的平面中心势 $V(\rho)$，$V$ 已除以约化质量。写
$$
p_\rho=\dot\rho,\quad \dot\theta=h/\rho^2,\quad
\varepsilon=\frac{p_\rho^2}{2}+U_h(\rho),\qquad
U_h(\rho)=V(\rho)+\frac{h^2}{2\rho^2}.
$$
假定径向能量允许区间中有一段 $[\rho_-,\rho_+]$，两端是单根的转向点、内部 $\varepsilon>U_h$；只追踪这一段对应的往返，不将它与别的势阱混在一起。令
$$
P(\rho;\varepsilon,h)=\sqrt{2(\varepsilon-U_h(\rho))},\qquad
J_r(\varepsilon,h)=\frac1{2\pi}\oint p_\rho\,d\rho
=\frac1\pi\int_{\rho_-}^{\rho_+}P(\rho;\varepsilon,h)\,d\rho .
\tag{7.1}
$$
上半周 $p_\rho=P$ 且 $\rho$ 递增，下半周 $p_\rho=-P$ 且 $\rho$ 递减，两笔面积相加。角向的作用量是 $\frac1{2\pi}\int_0^{2\pi}h\,d\theta=h$；这里的一圈指角坐标自身的基本周期，不要求实际轨道恰用一次径向往返就合上。

## 7.2 作用量的两个导数给出周期和转角

**定理 7.1（作用量与两个观测量）。** 设 $V$ 光滑、上述两转向点是单根，则在两参数的局部邻域有
$$
\frac{\partial J_r}{\partial\varepsilon}\bigg|_h=\frac{T_r}{2\pi},
\qquad
\frac{\partial J_r}{\partial h}\bigg|_\varepsilon=-\frac{\Delta\theta}{2\pi},
\tag{7.2}
$$
其中 $T_r$ 是一次径向往返的时间，$\Delta\theta$ 是其间的实际累计转角，不按 $2\pi$ 取模。

**证明。** 在径向区间内部，$\partial_\varepsilon P=1/P$，$\partial_h P=-h/(\rho^2P)$。移动积分端点不会增加边界项，但必须先处理这两个导数在端点的根式奇性。由单根条件，端点光滑依赖参数，并可局部写 $P^2=(\rho-\rho_-)(\rho_+-\rho)G(\rho;\varepsilon,h)$，其中 $G$ 光滑且在闭区间为正。用
$$
\rho=\rho_-+(\rho_+-\rho_-)\sin^2 u,\qquad 0\le u\le\pi/2 ,
$$
换到固定区间，$P$ 和 $\partial_u\rho$ 都含 $\sin u\cos u$ 因子，积分可对参数微分。对任一参数 $\lambda$，乘积求导把被积项拆成 $(\partial_\lambda P)\partial_u\rho+\partial_u(P\partial_\lambda\rho)$，第一项的根式奇性由 $\partial_u\rho$ 抵消，第二项在两端的原函数值是零。故只留下对 $P$ 在固定 $\rho$ 下的偏导积分。出发与返回各经历一次径向区间，用 $dt=d\rho/P$ 和 $d\theta=h\,dt/\rho^2$ 计算去程，返回的时间和转角相同，就得到 (7.2)。

因此若反解成 $\varepsilon=\mathcal E(J_r,h)$，有
$$
\Omega_r=\frac{2\pi}{T_r}=\partial_{J_r}\mathcal E,\qquad
\Omega_\theta=\frac{\Delta\theta}{T_r}=\partial_h\mathcal E\big|_{J_r}.
\tag{7.3}
$$
第一式由正的 $\partial_\varepsilon J_r$ 取倒数，第二式由固定 $J_r$ 作隐微分。$\Omega_\theta$ 是一整个径向周期的平均转速，不是瞬时的 $h/\rho^2$。这些推导不要求先构造全局的作用角坐标。

## 7.3 Kepler 椭圆的面积可以算到底

**定理 7.2（Kepler 径向作用量）。** 对 $V=-\kappa/\rho$、$0<e<1$ 的椭圆，半长轴 $a=-\kappa/(2\varepsilon)$，有
$$
J_r=\sqrt{\kappa a}(1-\sqrt{1-e^2})=\frac{\kappa}{\sqrt{-2\varepsilon}}-h,\qquad
\mathcal E(J_r,h)=-\frac{\kappa^2}{2(J_r+h)^2}.
\tag{7.4}
$$

**证明。** 用第四章的偏近点角 $\chi\in[0,\pi]$ 参数化去程，$\rho=a(1-e\cos\chi)$，$n=\sqrt{\kappa/a^3}$，并由 Kepler 方程得 $\dot\chi=n/(1-e\cos\chi)$。所以
$$
J_r=\frac{a^2n}{\pi}\int_0^\pi\frac{e^2\sin^2\chi}{1-e\cos\chi}\,d\chi.
$$
分子可写为 $(1-e\cos\chi)(1+e\cos\chi)-(1-e^2)$，而用 $\tan(\chi/2)$ 作代换得
$$
\int_0^\pi\frac{d\chi}{1-e\cos\chi}
=2\int_0^\infty\frac{dw}{(1-e)+(1+e)w^2}
=\frac{\pi}{\sqrt{1-e^2}}.
$$
故 $J_r=a^2n(1-\sqrt{1-e^2})$。又 $h^2=\kappa a(1-e^2)$，$a^2n=\sqrt{\kappa a}$，直接整理即得 (7.4)。圆轨道虽然没有两个单根端点，公式可沿 $e\to0$ 连续延拓给 $J_r=0$；不要把这个极限说成圆上仍有可见的径向振幅。

式 (7.4) 只通过 $J_r+h$ 读出能量，所以式 (7.3) 的两个频率相同，都是 $\kappa^2/(J_r+h)^3=\sqrt{\kappa/a^3}$。对同一 $\kappa$，保持 $J_r+h$ 也就保持周期，却可以改变偏心率。从作用角观点理解这项特殊的频率重合，可对读 [David Tong 的 Hamilton 动力学讲义](https://www.damtp.cam.ac.uk/user/tong/dynamics/dynhtml/S4.html) 的 Kepler 小节。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 取 $\kappa=1,h=1,e=1/2$ 的 Kepler 椭圆。求半长轴、径向作用量、径向周期和两种频率。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 固定 $h,\kappa>0$，令 $\delta=\varepsilon+\kappa^2/(2h^2)>0$ 是刚离开圆轨道能量的增量。把 $J_r$ 对 $\delta$ 展开到一阶，再从 $U_h$ 在圆轨道的二阶导数独立求线性径向频率。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 取 $\kappa=4,J_r+h=8$。比较 $h=4$ 与 $h=4\sqrt3$ 两条轨道的半长轴、偏心率、周期和转角。为什么角动量增大并不要求周期变长？

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 在固定 $h$ 的非圆有界 Kepler 轨道上，证明 $J_r$ 关于 $\varepsilon$ 严格递增且严格凸。分别讨论 $\varepsilon$ 趋向圆轨道能量及趋近零时，$J_r$ 与径向周期怎样变化。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 改取平面谐振势 $V(\rho)=\omega^2\rho^2/2$，$\omega>0$。设 $h>0$，沿非圆有界轨道用 $s=\rho^2$ 推出 $s''+4\omega^2s=4\varepsilon$。用式 (7.2) 和圆轨道处 $J_r=0$ 求径向作用量及每次径向往返的转角。

</div>
