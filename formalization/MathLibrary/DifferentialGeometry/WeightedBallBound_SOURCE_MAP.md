# Exercise 50.3 — actual weighted ball volume bound

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter50 lines175–179, answer2505–2509, context5–16/128–159.

原50.3及完整配答。真实加权Measure的Metric.ball（非任意体积数），复用前已验EuclideanWeightedRadial.flat_model_volume计算实有效维4、κ=0的实际模型积分V(R)=R⁴/4，故V(2)=4，V(5)=625/4，比值625/16。真实极坐标角积分及已验WeightedBishopAverage.original_exercise的比较式(50.9)给出μ(B5)≤625/16·μ(B2)≤1875/16，不归一化真实测度。将原书有限球质量明确列为前置（完备黎曼流形闭球紧、光滑权重的已有事实），从ENNReal原实际μ(B2)≤3转换真toReal，并将最后界还原为真实ENNReal测度上界；不声称本练习证明一般Ricci下界的极坐标公式/径向单调性。

Exact source SHA256: 8f23c84ce791d20100259f00862b750fe6a5858a4dc3cf4db0a7a74a78e58386

Exact answer SHA256: 8b0449859c95d3cfde804e3a32e6d1ff0d8f4e19f88d4bcc9d8778cd44f6f6c9
