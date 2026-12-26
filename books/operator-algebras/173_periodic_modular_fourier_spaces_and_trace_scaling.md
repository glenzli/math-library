# 第一百七十三章　周期模群的 Fourier 分次与部分等距的迹缩放

上一章识别出非均匀乘积态的中心化子为具有归一迹的超有限 II$_1$ 因子。原 III 型因子在这个中心化子之外的结构可以通过周期模群组织起来：把不同的模相位看作不同的谱次数，就得到非交换 Fourier 分解。本章构造每个模次数的投影及 Fejér 强星逼近，证明频率空间的乘法、伴随和状态平方正交规律。最后从局部密度矩阵推导不同模次数对应的左右支撑迹缩放，并使用极分解和中心化子的有限迹解释为何非零次数的酉元不能存在。我们仍然不把该具体结构未经进一步定理就直接认作完整的因子分类公式。

## 173.1　周期群与 Fourier 次数

继续使用 $r=p/q>1$ 的无穷非均匀二阶乘积，$\varphi$ 的模群为 $\sigma_s^\varphi$，其最小正恒等时间为
$$
T=\frac{2\pi}{\log r},
$$
这是定理 171.4 已证明的结论。因此 $(\sigma_s^\varphi)$ 可视为圆群 $\mathbb R/T\mathbb Z$ 在 $M$ 上的作用。对任意整数 $k$，定义模次数空间
$$
M_k=\{a\in M:\sigma_s^\varphi(a)=r^{iks}a\ \text{对所有 }s\in\mathbb R\}.
\tag{173.1}
$$
特别地 $M_0=M_\varphi$。因为模自同构为星代数自同构，固定次数空间为超弱闭线性子空间，且
$$
M_kM_\ell\subseteq M_{k+\ell},\quad
M_k^*=M_{-k}.
\tag{173.2}
$$
这两式只描述包含关系，不宣称任意相加次数的元素都能分解为恰两个元素的乘积。

**命题 173.1（每个次数非空）。** 对任意 $k\in\mathbb Z$，$M_k$ 都包含非零元素。

**证明。** $M_0$ 含单位。由 (171.1)，每个位置的 $b_n=L_n(E_{12})$ 属于 $M_1$，其伴随属于 $M_{-1}$。对 $k>0$，取 $k$ 个不同位置的 $b_n$ 相乘；它是有限张量的非零矩阵单位，属于 $M_k$。对负数取其伴随，即得结论。证毕。

## 173.2　Fourier 投影与约化期望

对 $a\in M$ 与整数 $k$，定义
$$
\mathcal E_k(a)=\frac1T\int_0^T r^{-iks}\sigma_s^\varphi(a)\,ds.
\tag{173.3}
$$
该算子积分以强算子意义理解。因 $\sigma_s^\varphi(a)=\Delta_\varphi^{is}a\Delta_\varphi^{-is}$，模酉群强连续，所以对每个 Hilbert 向量， integrand 的作用是连续向量函数；通过向量的 Riemann 积分得到有界线性算子，范数不超过 $\|a\|$。伴随 integrand 也强连续，因此 Riemann 和在强星意义收敛到积分，所得属于强闭的 $M$。相位系数的复共轭恰在伴随时出现，所以定义没有把 Fourier 投影错误认为全都是正映射。

**命题 173.2（Fourier 投影的性质）。** 对任意 $k,\ell\in\mathbb Z$，
$$
\mathcal E_k(a)\in M_k,\quad
\mathcal E_k|_{M_k}=\mathrm{id},\quad
\mathcal E_k\mathcal E_\ell=0\ (k\ne\ell),\quad
\mathcal E_k(a)^*=\mathcal E_{-k}(a^*).
$$

**证明。** 对任意实 $u$，由周期换元及模群乘法律，
$$
\sigma_u^\varphi(\mathcal E_k(a))
=\frac1T\int_0^T r^{-iks}\sigma_{u+s}^\varphi(a)\,ds
=r^{iku}\mathcal E_k(a).
$$
这里可以将 $\sigma_u^\varphi$ 作用移入积分，因为它由固定酉元共轭实现于表示空间，故强星连续。若 $a\in M_\ell$，则
$$
\mathcal E_k(a)=\frac1T\left(\int_0^T r^{i(\ell-k)s}\,ds\right)a
=\begin{cases}a,&k=\ell,\\0,&k\ne\ell.\end{cases}
$$
这给投影与互相消去。最后对强星积分取伴随，相位变为其复共轭，得到所述伴随式。证毕。

**定理 173.3（中心化子的正规条件期望）。** $\mathcal E_0:M\to M_\varphi$ 是忠实正规保 $\varphi$ 的含幺完全正条件期望。

**证明。** $\mathcal E_0$ 是一族含幺星自同构的归一时间平均，故含幺且完全正（在每级矩阵上，正矩阵的 Riemann 和仍正，取强极限保持正性）。由命题 173.2，它固定 $M_0$ 且像属于 $M_0$。对 $a,b\in M_0$，将 $\sigma_s^\varphi(a x b)=a\sigma_s^\varphi(x)b$ 积分得双模性，因此是条件期望。由于 $\varphi$ 在模群下不变（模酉群固定 $\Omega$，也可由所有局部态保持性推出），$\varphi(\mathcal E_0(x))=\varphi(x)$。这保证期望忠实（对正元 $\mathcal E_0(x)=0$ 则 $\varphi(x)=0$）。

为证明正规性，对任意有界递增正网 $a_i\uparrow a$，记 $b=\sup_i\mathcal E_0(a_i)$（由 $M$ 的单调完备性存在），则 $b\le\mathcal E_0(a)$。因为 $\varphi$ 正规且保持，
$$
\varphi(b)=\sup_i\varphi(\mathcal E_0(a_i))
=\sup_i\varphi(a_i)=\varphi(a)=\varphi(\mathcal E_0(a)).
$$
两者差为正元且忠实状态为零，故 $b=\mathcal E_0(a)$，即正规性。证毕。

## 173.3　Fejér 强星逼近

一般元素并不必只含有限个模次数。为避免假设其普通 Fourier 级数范数收敛，采用圆群的 Fejér 核。

**定理 173.4（模 Fourier 的 Fejér 逼近）。** 对所有 $a\in M$，
$$
F_N(a)=\sum_{|k|\le N}\left(1-\frac{|k|}{N+1}\right)\mathcal E_k(a)
\ \longrightarrow a
\quad\text{强星收敛},
\tag{173.4}
$$
且 $\|F_N(a)\|\le\|a\|$。

**证明。** 定义周期非负核
$$
K_N(s)=\frac1{N+1}\left|\sum_{j=0}^{N}r^{ijs}\right|^2.
$$
展开平方得 $K_N(s)=\sum_{|k|\le N}(1-|k|/(N+1))r^{iks}$，零次系数一，故 $\frac1T\int_0^T K_N(s)\,ds=1$。由于核关于反频率对称，将 (173.3) 代入 (173.4) 得
$$
F_N(a)=\frac1T\int_0^T K_N(s)\sigma_s^\varphi(a)\,ds.
$$
非负核归一，故算子范数不超过 $\|a\|$。

给任意向量 $\xi$ 和任意 $\varepsilon>0$，由 $\sigma_s^\varphi(a)\xi$ 的强连续性以及周期性，在接近 $0$ 或 $T$ 的小区域上，$\|(\sigma_s^\varphi(a)-a)\xi\|<\varepsilon$。在余下闭区间中，$|1-r^{is}|$ 有统一正下界，由几何和公式，
$$
K_N(s)=\frac{|1-r^{i(N+1)s}|^2}{(N+1)|1-r^{is}|^2}
\le \frac{C}{N+1}.
$$
于是积分差作用于 $\xi$ 的范数至多为 $\varepsilon$ 加一个趋于零的量（余下区域内差值范数至多 $2\|a\|\|\xi\|$）。这给 $F_N(a)\to a$ 强收敛。对伴随应用同一论证，并用 $F_N(a)^*=F_N(a^*)$，得到强星收敛。证毕。

模次数空间的有限和因此强星稠密于整个因子。更细致地，在状态平方空间中有严格的正交分次。

**推论 173.5（不同模次数的正交与 Parseval）。** 若 $a\in M_k,b\in M_\ell$ 且 $k\ne\ell$，则 $\varphi(a^*b)=0$。对任意 $a\in M$，
$$
\|a\Omega\|^2=\sum_{k\in\mathbb Z}\|\mathcal E_k(a)\Omega\|^2.
\tag{173.5}
$$

**证明。** 由保态性及 (173.2)，有 $\varphi(a^*b)=r^{i(\ell-k)s}\varphi(a^*b)$ 对任意 $s$ 成立。若 $k\ne\ell$，可取相位不为一的 $s$，故内积为零。于是 Fejér 和的不同频率向量两两正交，由 (173.4) 在 $\Omega$ 上收敛，
$$
\|a\Omega\|^2=\lim_N\sum_{|k|\le N}
\left(1-\frac{|k|}{N+1}\right)^2\|\mathcal E_k(a)\Omega\|^2.
$$
各非负权重随 $N$ 增大单调趋于一（若 $|k|>N$ 可视为零），由非负项的单调收敛即得 (173.5)。证毕。

## 173.4　模次数的迹缩放

**定理 173.6（状态平方缩放）。** 对 $a\in M_k$，
$$
\varphi(aa^*)=r^k\varphi(a^*a).
\tag{173.6}
$$

**证明。** 先设 $a\in M_n\cap M_k$，局部密度为 $D_n=D^{\otimes n}$。在其本征基下，$\sigma_s^\varphi(a)=r^{iks} a$ 表明 $a$ 的非零矩阵系数仅出现在密度本征值比恰为 $r^k$ 的位置。等价地，
$$
D_n a=r^k a D_n.
$$
故普通矩阵迹的循环性给
$$
\varphi(aa^*)=\operatorname{tr}(D_n aa^*)
=\operatorname{tr}(a^*D_n a)
=r^k\operatorname{tr}(a^*aD_n)=r^k\varphi(a^*a).
$$

对一般 $a\in M_k$，由第 172 章期望与模群交换，$E_n(a)\in M_n\cap M_k$。这些元素强星趋于 $a$，且范数一致不超过 $\|a\|$，所以 $E_n(a)^*E_n(a)$ 与 $E_n(a)E_n(a)^*$ 分别强趋于 $a^*a,aa^*$。向量态取极限即得结论。证毕。

**推论 173.7（部分等距的支撑迹比）。** 若 $v\in M_k$ 为部分等距，则其初投影 $v^*v$ 和终投影 $vv^*$ 均属于 $M_\varphi$，且以该中心化子的归一迹 $\varphi$ 计算，
$$
\varphi(vv^*)=r^k\varphi(v^*v).
\tag{173.7}
$$
如果 $a\in M_k$ 为任意非零元素，则其极分解 $a=v|a|$ 中的部分等距也在 $M_k$。

**证明。** 初、终投影之归属由 (173.2) 的次数相加得到，取 $a=v$ 使用 (173.6) 即得迹等式。对于极分解，$a^*a$ 次数零，故 $|a|$ 也属于固定点代数（由连续泛函演算）。对每个模时间 $s$，
$$
\sigma_s^\varphi(a)=\sigma_s^\varphi(v)|a|
=r^{iks}v|a|.
$$
两个部分等距均具有同一初投影，即 $|a|$ 的支撑投影。由极分解部分等距的唯一性，$\sigma_s^\varphi(v)=r^{iks}v$，所以 $v\in M_k$。证毕。

特别地，如果 $v\in M_k$ 是酉元，那么 (173.7) 左右的投影均为单位，必 $1=r^k$，从而 $k=0$。对于 $k>0$，第 $k$ 次数的非零矩阵单位的初终投影可在中心化子中有不同迹：例如 $v=b_1\cdots b_k$，则
$$
\varphi(v^*v)=q^k,\quad
\varphi(vv^*)=p^k=r^k q^k.
$$
这种迹缩放正说明原 III 型因子可以将中心化子中不同迹的投影通过具有非零模次数的部分等距联系起来，而中心化子内部的部分等距仍必须保持迹。

## 习题

[查看本章题解](SOLUTIONS.md#第一百七十三章)

<div data-mb-exercise="ch173-ex01">

**练习 173.1（局部矩阵单位的次数）。** 在两个张量位置上，求 $E_{12}\otimes E_{12}$、$E_{12}\otimes E_{21}$、$E_{22}\otimes E_{21}$ 对应元素的模次数，并求其对偶伴随的次数。

</div>

<div data-mb-exercise="ch173-ex02">

**练习 173.2（Fourier 投影的手算）。** 若 $a=b_1+b_1^*+P_2$，其中 $P_2$ 为第二位置的对角投影 $L_2(E_{11})$，求所有 $\mathcal E_k(a)$ 和 Fejér 和 $F_N(a)$（$N\ge1$）。

</div>

<div data-mb-exercise="ch173-ex03">

**练习 173.3（平方范数正交）。** 对 $a=b_1+b_1^*+P_2$，计算 $\|a\Omega\|^2$。分别用模次数正交与直接的有限矩阵展开核对。

</div>

<div data-mb-exercise="ch173-ex04">

**练习 173.4（极分解与迹约束）。** 若 $v\in M_k$ 为非零部分等距且 $k>0$，证明 $\varphi(v^*v)\le r^{-k}$。解释为什么不存在 $k>0$ 次数的等距算子（即 $v^*v=1$）。

</div>

<div data-mb-exercise="ch173-ex05">

**练习 173.5（截断与模次数）。** 证明有限头期望 $E_n$ 保持各模次数，并且与所有 $\mathcal E_k$ 交换。利用前章的有限头逼近，说明每个 $a\in M_k$ 可由同次数的局部有限矩阵元素强星逼近。

</div>
