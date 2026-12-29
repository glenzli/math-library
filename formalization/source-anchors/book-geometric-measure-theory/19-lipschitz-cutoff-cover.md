# #h-ce88a365cbb3c08e 像的覆盖尺度和费用

命题 #h-a88b1f498c303b48（像的覆盖费用上界）：设 $f:X\to Y$ 是度量空间之间的 $L$-Lipschitz 映射。若 $L>0$，则对任意 $E\subset X$、$s>0$ 和 $\delta>0$，
$$
\mathcal H^s_{L\delta}(f(E))\le L^s\mathcal H^s_\delta(E),
\qquad
\mathcal H^s(f(E))\le L^s\mathcal H^s(E).
$$
若 $L=0$，则对任意 $E\subset X$ 和 $s>0$，有 $\mathcal H^s(f(E))=0$。

**证明。** 练习 1.4 已处理欧氏空间的情形；其推送覆盖的论证不依赖线性结构。先设 $L>0$，取 $E$ 的任一尺度 $\delta$ 的覆盖 $(U_i)$。集合 $f(U_i\cap E)$ 覆盖 $f(E)$，且由定义 3.1，
$$
\operatorname{diam}f(U_i\cap E)\le L\operatorname{diam}U_i\le L\delta.
$$
所以像的这组覆盖费用至多是原费用的 $L^s$ 倍。对原覆盖取下确界，得到第一式。再令 $\delta\downarrow0$；由于 $L\delta$ 也趋于零，得到第二式。若 $L=0$，任意两个像点的距离都是零，故 $f(E)$ 至多有一个点。
