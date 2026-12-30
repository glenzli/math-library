# Exercise 44.1 — true Gaussian soliton gradient flow and invariant metric

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter44 lines163–167, answer2259–2263, context chapter44 5–35.

完整源习题及配答。实际任意维 Euclidean ℝⁿ、真实范数平方势和Mathlib Riesz梯度以及梯度Fréchet导数/Hessian，得∇u=λx、Hess=λg。全正尺度时间域 c=1−2λt>0，含0连通开域，真实 sqrt和逆根导数，与c^(−1/2)等价；构造真实逐点伸缩φ_t、逆映射、初值和实际时间导数满足源X_t=c^−1∇u，而非只写代数缩放。任意同ODE真可微解乘√c得实际导数零，连通证明唯一，无额外完备性假设。真实空间Fréchet导数诱导的拉回Euclidean内积精确乘c^−1，源(44.2)再乘c为实际全部点全部切向量对原度量、实际时间导数零，应用原书明确给定Euclidean Ricci恒零，核对原流不变。仅处理原Gaussian实例，不声称独立完成一般孤子的多图Ricci流公式。

Exact source SHA256: c48871eda4989bf20a51042b3fb89a3db077d66cac6549aa4d2214ad57b1a970

Exact paired answer SHA256: 7c3908a3798180dde8e281996038b8639c315fabdb2b964efe361b988d4780f4
