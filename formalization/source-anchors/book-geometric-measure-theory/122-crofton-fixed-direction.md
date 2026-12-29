# #h-da94cc790412b377 单个方向的计数公式

命题 #h-66f020f824cdbe36（单个方向的计数公式）：对每个固定 $\theta$，
$$
\int_{\mathbb R}N_E(\theta,t)\,dt
=\int_E |u_\theta\cdot\tau_E(x)|\,d\mathscr H^1(x).
\tag{13.1}
$$

**证明。** 按第十一章定理 11.3 的分解，将 $E$ 去掉一份零长集 $Z$ 后，写成不交的 Borel 块 $G_i=\gamma_i(A_i)$，各 $\gamma_i$ 在有界区间上 Lipschitz，在 Borel 子集 $A_i$ 上双 Lipschitz、可微且速度非零。此处可取 $\tau_E(\gamma_i(s))=\gamma_i'(s)/|\gamma_i'(s)|$，除一个零长例外外，它与近似切线一致；导数的 Borel 性与这些块的可逆性也给可测代表。

对实值曲线 $p_\theta\circ\gamma_i$ 应用第十章带重数的面积公式，得到
$$
\int_{\mathbb R}\#(G_i\cap L_{\theta,t})\,dt
=\int_{A_i}|u_\theta\cdot\gamma_i'(s)|\,ds.
$$
左边可以按图形交点计数，因为 $\gamma_i$ 在 $A_i$ 上单射。右边再用同一章的单射块带权公式，就是 $\int_{G_i}|u_\theta\cdot\tau_E|\,d\mathscr H^1$。$p_\theta(Z)$ 是零测集，因为投影 $1$-Lipschitz，所以几乎每个 $t$ 看不到遗漏的 $Z$。对不交块相加就得结论。方向与切线垂直的部分可以投影到零测值，即使少数截线上会积累无穷多个交点。
